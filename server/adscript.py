"""Sponsor reads found by rules alone: how a read opens, what it offers, and how the show comes back.

Used when the model is not installed. The phrase lists come from reading the ad passages of the cached transcripts.
A wrong skip is worse than a missed ad, so an opener alone is only labeled: a skip also needs an offer, or an
explicit return to the show.
"""
import bisect
import difflib
import functools
import re

import admatch
import adphrases

SCRIPT_VERSION = 6

MAX_READ_S = 240.0
PITCH_STARTS_S = 17.0       # a long read starts selling at once; "more about them at the end" goes back to the show
INTRODUCTION_S = 15.0
MAX_SECTION_S = 420.0       # a sponsored game or sketch between a sponsor's introduction and its offer
SAME_READ_S = 75.0          # ... unless the same brand's link comes up again, or the show has not come back from its break
GAP_BEFORE_OFFER_S = 80.0   # a scripted read can run over a minute before its first link or code
GAP_AFTER_OFFER_S = 26.0    # links and codes are repeated within seconds; a longer silence means the read is over
RETURN_AFTER_OFFER_S = 25.0
RETURN_SOON_S = 12.0
BREAK_BEFORE_S = 25.0
NAMED_IN_OPENER_S = 15.0    # a sponsor called "Boot.dev" is being named here, not offered
SENTENCE_MAX_S = 9.0
BACK_GAP_S = 40.0
BACK_MAX_S = 110.0
NAME_FIRST = re.compile(r"(?:is|are|who|who'?s|they|they'?re|ने)(?!\S)", re.I)   # openers that follow the sponsor's name
# An opener that says it is one begins its read: what came before is the show, even if it already used the product.
SIGNPOST = re.compile(r"\b(?:okay|ok|alright|all right|anyway|quick(?:ly)?|before|speaking of|by the way|one (?:more|last) thing|"
                      r"(?:want|need|have|like|let me) (?:to )?(?:tell|talk|mention|thank))\b|वैसे|पहले|एक मिनट", re.I)
PRAISE = re.compile(r"\b(?:fan of|love|loves|recommend|favou?rite|obsessed with|rely on|swear by)\b(?: \S+){0,3} ?$", re.I)
EXPLAIN = re.compile(r"^\S*(?: \S+){0,2}? (?:is an?|is the|makes?|lets?|helps?|gives?|offers?|connects?|fix(?:es)?|fixed|works|covers?|covered)\b", re.I)
NAME_SEARCHES = 30          # each reads the whole transcript: a caption file made of openers must not take forever
TEASE = re.compile(r"\bmore (?:about|on|from) (?:\S+ ){1,4}?(?:later|at the end|in a (?:bit|minute|moment|second)|soon)\b", re.I)
MAX_EVENTS = 1000           # the busiest real video has a tenth of this: more is not speech, and following it all would take minutes
MAX_OPENERS = 150
MAX_READ_WORDS = 4000       # in MAX_READ_S: twice as fast as anyone speaks
NAME_NEAR_W = 9             # words around an opener in which its sponsor is named

TLD = r"(?:com|org|net|io|co|ai|app|dev|gg|tv|me|deals|shop|store|fm|ly|xyz)"
THIS = r"(?:this|today'?s|this week'?s|the)"
SHOW = r"(?:video|episode|show|podcast|vlog|stream|part|portion|section|segment|message)"

# Openers that can only mean an ad read: enough, with an explicit return to the show, even if no offer is heard.
FORMAL_OPEN = (
    r"\bsupport (?:for|of) (?:\S+ ){0,4}?comes? from\b|\bfor (?:the|this) show comes from\b|"
    rf"\b{THIS} (?:\w+ )?{SHOW}(?: of (?:\S+ ){{1,5}}?)? ?(?:is|was) (?:also |proudly |kindly |partly |being )?"
    r"(?:sponsored|brought to you|supported|presented|made possible)(?: \w+)? by\b|"
    r"\bthis (?:is|was) (?:\w+ )?brought to you by\b|\b(?:quick |short )?word from (?:our|today'?s|this|the) [\w' ]{0,20}sponsors?\b|"
    r"\b(?:it'?s|this is) an ad(?=[.!])")
LOOSE_OPEN = (
    rf"\b(?:today'?s|this (?:video|episode|week|month)'?s) (?:\w+ ){{0,2}}sponsors?\b|\bsponsors? (?:for|of) (?:this|today'?s)\b|"
    r"\bour (?:\w+ )?sponsors?\b|\bwho (?:is|are) (?:the|our|today'?s) sponsors?\b|\bwho (?:kindly )?sponsored (?:this|today'?s)\b|"
    r"\b(?:i|we|i'?ve|we'?ve|i'?m|we'?re)(?: \w+){0,2} (?:partnered|teamed|partnering|teaming) (?:up )?with\b|\bwanted to partner with\b|"
    r""
    r"\b(?:is|are|who'?s) (?:\w+ )?(?:sponsoring|supporting) (?:this|today'?s)\b|\bsponsor number \w+ is\b|\b(?:my|our) (?:first|second|third|next|other|last|final) sponsor\b|\bsponsors to thank\b|\b(?:first|second|third|next|other) sponsor (?:is|today)\b|"
    r"\b(?:quick|short) word about\b|\bsponsored by\b|\bbrought to you by\b")
THANKS = r"\b(?:thanks?|thank you)(?: so much| again| very much)?(?! (?:to )?(?:all |everyone|everybody|you\b|(?:my|our|the) (?:\w+ )?(?:patrons?|members?|viewers|subscribers|listeners|supporters)))(?: to)? (?:[\w.'&-]+ ){1,5}?for (?:sponsoring|supporting (?:this|the|our)|partnering)\b"
NOT_AN_AD = re.compile(
    r"\b(?:not|n't|never|no|without|sometimes|aren'?t|isn'?t|did they|used to|state|study|studies|research|paper|report|campaign|museum|event|team|tournament|mission|visa|trips?|were|been)\b[^.?!]{0,28}$|\b(?:got|get|getting|gets) (?:\w+ )?$", re.I)

OFFER = {
    "link": rf"\b[\w-]+ ?\. ?{TLD} ?(?:/|slash) ?\w+|\bdot {TLD} (?:/|slash) \w+|"
            r"\b\w+(?:com|org|net|io|app) (?:forward )?slash \w+|\b\w+ (?:com|org|net|io|co|app|ai|so|dev|gg|tv|me) ?(?:/|(?:forward )?slash) ?\w+|"
            r"\b[\w-]{2,}\.[a-z]{2,8}/\w+",
    "code": r"\b(?:use|using|with|enter) (?:the |my |our |promo |discount |checkout |that ){0,4}code\b(?! (?:like|to|that|in|is|and|for|or|which|it)\b)|\bpromo ?code\b|\bcode [A-Z][A-Z0-9]{3,}\b|\bcheckout code\b",
    "percent": r"\b\d+ ?(?:%|percent) (?:off|discount)\b|\b\w+ ?(?:%|percent) off\b|\bhalf off\b|\$ ?\d+ off\b|\b\w+ dollars off\b|\b(?:big|exclusive|special) (?:\d+% )?discount\b",
    "trial": r"\bfree trial\b|\bfree (?:[\w-]+ ){0,3}for (?:a|one|life|your first)\b|\b(?:days?|months?|weeks?) (?:of )?(?:[\w ]{0,14})?free\b|\bfree for (?:\d+|\w+ (?:days?|weeks?|months?))|\b\$1 per month\b|\bmoney.?back guarantee\b|\bno credit card\b|\bget started (?:building )?(?:for )?free\b|\btry it (?:totally |right now |now )?(?:for )?free\b",
    "qr": r"\b(?:scan|scanning|use|hit) (?:\w+ ){0,3}qr code\b|\b(?:this|my) qr code\b|\bscan (?:the|this|my) code\b",
    "description": r"\blinks?(?:'s| is| are)? (?:down )?(?:in|below in) (?:the|my|our) (?:description|bio)\b|\b(?:link|links) (?:down )?below\b|\blinks? (?:is |are )?in (?:the|my|our) (?:show notes|description)\b",
    "terms": r"\brules and restrictions\b|\bterms (?:and conditions )?(?:may )?apply\b|\bsee (?:the )?website for (?:more )?details\b|\bwhile supplies last\b",
    "domain": rf"\b(?!your\b|dot\b|their\b)[\w-]{{3,}}\.{TLD}\b",
}
WEAK = r"\b\w+ slash \w+|\b(?:head (?:over )?to|sign up|learn more at|get started|check (?:them|it) out|download the|go to)\b"

RETURN = (
    r"\b(?:now,? |and now,? |okay,? |alright,? |all right,? |anyways?,? |so,? |and with that,? |with that,? |but ){0,6}"
    r"(?:let'?s (?:just )?(?:get |jump |go |dive )?(?:right )?back (?:to|into|in)\b|"
    r"(?:right )?back to (?:the|our|this|today'?s) (?:show|story|stories|video|episode|investigation|podcast|game|build|topic|main)\b|"
    r"welcome back\b|we(?:'re| are) back\b|"
    r"our next (?:story|post|one|question) (?:comes|is)\b)|"
    r"\bnow,? back to \w+")
SENTENCE_RETURN = r"(?:(?<=[.!?] )|(?<=[.!?]))(?:and |now |okay |anyway |so )?[Bb]ack to [A-Za-z]"

# The creator's own things. Never skipped: these are label-only categories.
OWN = re.compile(
    r"\bpatreon\b|\bmemberships?\b|\bbecome a member\b|\bbeing a member\b|\bmerch\b|\bnewsletter\b|\bour (?:other )?(?:platform|website|store|shop|app|course|channel|clothing)\b|"
    r"\bmy (?:\w+ ){0,3}(?:app|course|book|store|shop|brand|newsletter|diary|diaries|album|podcast|channel)\b|\bad.free (?:videos?|episodes?)\b|"
    r"\bask us\b|\bbonus episode\b|\bthese diaries\b|\bthe diary\b|"
    r"(?:मेरे|मेरा|मेरी|हमारा|हमारे|हमारी|अपने|अपनी) (?:\S+ ){0,2}?(?:कोर्स|क्लास|वर्कशॉप|चैनल|बुक|किताब|ऐप|टूर|मर्च)", re.I)

OWNER = re.compile(r"\bmy (?:own |new )?(?:company|business|startup)\b|\b(?:i|we) (?:co-?)?(?:own|founded)\b|\b(?:i|we) started (?:my|our|a|this)\b", re.I)
# Openers that name a product and never say that anyone paid: the creator's own products are sold in the same words.
PRODUCT_OPEN = re.compile(r"check out|you can|why i |click the link|let me|next up|up next|and finally|\S+\.(?:com|in|co|store) ", re.I)

SHOW_YOU_RE = re.compile(r"\blet me show you something\b", re.I)
BREAK_RE = re.compile(r"\b(?:be right back|right after this|(?:quick|short|ad) break|take a break|going to commercial)\b", re.I)
FORMAL_RE, LOOSE_RE, THANKS_RE = (re.compile(p, re.I) for p in (FORMAL_OPEN, LOOSE_OPEN, THANKS))
OPENERS, OFFERS, THANKS_MORE, SELLING, RETURNS = (
    [re.compile(p, re.I) for p in x] for x in (adphrases.OPENERS, adphrases.OFFERS, adphrases.THANKS, adphrases.SELLING, adphrases.RETURNS))
DENIED_AFTER = re.compile(r"^[^.?!।]{0,24}(?:नहीं|नही|\bnahi\b|\bnahin\b)", re.I)
CODE_WORD = re.compile(r"\bcode\b|कोड|कूपन|cup[oó]m|c[oó]digo", re.I)
PERCENT_WORD = re.compile(r"\d ?%|percent|परसेंट|पर्सेंट|प्रतिशत|डिस्काउंट", re.I)
WENT_BACK = re.compile(r"\b(?:go|goes|going|went|gone|come|comes|came|coming|get|gets|got|gave|give you|brought|take|took)\W+$", re.I)
OPEN_TO_EVERYONE = re.compile(r"\s*(?:you\b|viewers|listeners|people like you|our (?:patrons|members|supporters))", re.I)
OFFER_RE = {k: re.compile(p, 0 if k == "code" else re.I) for k, p in OFFER.items()}
OFFER_RE["code"] = re.compile(OFFER["code"].replace(r"\bcode [A-Z]", r"\b(?:[Cc]ode) (?-i:[A-Z])").replace("[A-Z0-9]{3,}", "(?-i:[A-Z0-9]{3,})"), re.I)
WEAK_RE, RETURN_RE, SENTENCE_RETURN_RE = re.compile(WEAK, re.I), re.compile(RETURN, re.I), re.compile(SENTENCE_RETURN)
SKIP_WORDS = {"the", "a", "an", "our", "my", "this", "today", "today's", "video", "episode", "sponsor", "sponsors", "is", "it", "for", "and", "so",
              "we", "i", "you", "if", "when", "by", "with", "comes", "from", "in", "them", "that", "now", "to", "of", "at", "who", "are", "which", "as", "i've", "i'm", "i'll", "you're", "it's", "if", "but", "their", "they", "he", "she", "there", "go", "get", "use",
              "just", "here", "with", "because", "what", "not", "whether", "see", "she's", "he's", "wait", "do", "did", "does"}


STOPS = ".?!)]।"             # ")" ends a sound note: "(bright music)"


LONG_WORD = re.compile(r"(\S{60})\S*(\S)")   # keeps the last character: it may end a sentence; no real word is this long, and matching slows with the square of its length
NUKTA = str.maketrans(dict(zip("\u0958\u0959\u095a\u095b\u095c\u095d\u095e\u095f", "कखगजडढफय")) | {"\u093c": None, "’": "'"})


def plain(text):
    """Captions spell dotted Devanagari letters two ways, and often drop the dot: matching ignores it."""
    return text.translate(NUKTA)


def letters(text):
    return re.sub(r"[^a-z0-9\u0900-\u0963\u0966-\u097f]", "", plain(text.lower()))


HINDI_SMALL = {letters(x) for x in "है हैं हूं हूँ था थे थी तो और को का की के ने में से पर भी ही यह ये वह वो इस उस इन उन आप हम मैं कि जो एक किया अब फिर आपको आपके अपने अपनी हमें मुझे उनको क्योंकि लेकिन प्लस".split()}


class Track:
    """The transcript as one string, with the word under every character."""

    def __init__(self, lines):
        self.words, self.line_of, self.at, parts = [], [], [], []
        pos = 0
        for i, l in enumerate(lines):
            for w in l.get("words") or [[l["start"], l["end"], l["text"]]]:
                text = LONG_WORD.sub(r"\1\2", str(w[2]).strip())
                if not text:
                    continue
                self.words.append((float(w[0]), float(w[1]), text))
                self.line_of.append(i)
                self.at.append(pos)
                parts.append(plain(text))
                pos += len(parts[-1]) + 1
        self.text = " ".join(parts)
        ends = sum(1 for w in self.words if w[2][-1] in STOPS)
        self.cased = sum(1 for w in self.words if w[2][:1].isupper()) * 40 >= len(self.words)
        self.punctuated = bool(self.words) and ends * 45 >= len(self.words)

    def word(self, char):
        lo, hi = 0, len(self.at) - 1
        while lo < hi:
            mid = (lo + hi + 1) // 2
            lo, hi = (mid, hi) if self.at[mid] <= char else (lo, mid - 1)
        return lo

    def sentence_start(self, w):
        if not self.punctuated:
            return w
        k = w
        while k > 0 and self.words[k - 1][2][-1] not in STOPS:
            k -= 1
            if self.words[w][0] - self.words[k][0] > SENTENCE_MAX_S:
                return w
        return k

    def sentence_end(self, w):
        if not self.punctuated:
            return w
        k = w
        while k < len(self.words) - 1 and self.words[k][2][-1] not in STOPS:
            k += 1
            if self.words[k][1] - self.words[w][1] > SENTENCE_MAX_S:
                return w
        return k


def brand_before(track, w):
    """The name in "the Eight Sleep Bed, our sponsor" and "Clean My Mac, who sponsored today's video"."""
    got = []
    for _, _, t in reversed(track.words[max(0, w - 6):w]):
        if t[-1] in ".?!" or (got and not t[:1].isupper()):
            break
        if t[:1].isupper():
            got.insert(0, t.strip(",:;"))
    return " ".join(got) if got and got[0].lower() not in SKIP_WORDS else ""


def brand_after(track, w):
    """The name an opener introduces: the capitalized words that follow it."""
    got = []
    if w and track.words[w - 1][2][-1] in ".?!":
        return ""
    for _, _, t in track.words[w:w + 6]:
        bare = t.strip(",.?!:;\"'()")
        bare = re.sub(r"'s$", "", bare)
        if bare[:1].isupper() and (got or bare.lower() not in SKIP_WORDS) or (got and bare.isdigit()):
            got.append(bare)
            if t[-1] in ",.?!:;" or len(got) == 3:
                break
        elif got or t[-1] in ".?!":
            break
    return " ".join(got)


def spoken_brand(track, w):
    """Captions without capitals: the word after the opener, if the next minutes keep repeating it."""
    if track.cased or w >= len(track.words):
        return ""
    name = letters(track.words[w][2])
    if len(name) < 4 or name in SKIP_WORDS:
        return ""
    t = track.words[w][0]
    again = sum(1 for x in track.words[w + 1:w + 700] if x[0] - t <= MAX_READ_S and letters(x[2]) == name)
    return name if again >= 2 else ""


def domain_name(text):
    m = (re.search(rf"\b([\w-]{{3,63}}) ?\. ?{TLD}\b", text, re.I)
         or re.search(rf"\b([\w-]{{3,63}})(?: dot | |\.)(?:{TLD}|so) ?(?:/|(?:forward )?slash)", text, re.I))
    return m.group(1) if m else ""


@functools.lru_cache(maxsize=20000)
def sounds(name):
    """A name as it is heard: captions split and respell one they do not know ("Roamly" as "roam lee")."""
    name = re.sub(r"ee|ea|ie|ey|y", "i", name.replace("ph", "f").replace("ck", "k").replace("c", "k"))
    return re.sub(r"(.)\1", r"\1", name)


def names_brand(track, w, keys):
    one = letters(track.words[w][2])
    two = one + letters(track.words[w + 1][2]) if w + 1 < len(track.words) else one
    for k in keys:
        if len(k) >= 6 and sounds(k) in (sounds(one), sounds(two)):
            return True
        if len(k) >= 4 and (k == one or k == two or one.startswith(k) or
                            (len(one) >= 5 and one[0] == k[0] and difflib.SequenceMatcher(None, one, k).ratio() >= 0.8)):
            return True
    return False


def events(track):
    out = []

    def add(kind, m, sub=""):
        a, b = track.word(m.start()), track.word(max(m.start(), m.end() - 1))
        out.append({"kind": kind, "sub": sub, "w": a, "w_end": b, "t": track.words[a][0], "t_end": track.words[b][1], "text": m.group(0).strip()})

    text = track.text
    scan = admatch.Scan(text)

    def real(m):
        return not (NOT_AN_AD.search(text[max(0, m.start() - 45):m.start()]) or DENIED_AFTER.search(text[m.end():m.end() + 32])
                    or OPEN_TO_EVERYONE.match(text[m.end():m.end() + 30]))
    for name, rx in (("formal", FORMAL_RE), ("loose", LOOSE_RE)):
        for m in scan.finditer(rx):
            if real(m):
                add("open", m, name)
    for rx in OPENERS:
        for m in scan.finditer(rx):
            if real(m):
                add("open", m, "loose")
    for rx in [THANKS_RE] + THANKS_MORE:
        for m in scan.finditer(rx):
            add("thanks", m)
    for rx in OFFERS:
        for m in scan.finditer(rx):
            said = m.group(0)
            add("offer", m, "code" if CODE_WORD.search(said) else "percent" if PERCENT_WORD.search(said) else "wording")
    for rx in SELLING:
        for m in scan.finditer(rx):
            add("weak", m)
    for name, rx in OFFER_RE.items():
        for m in scan.finditer(rx):
            add("offer", m, name)
    for m in scan.finditer(WEAK_RE):
        add("weak", m)
    for rx in [RETURN_RE, SENTENCE_RETURN_RE] + RETURNS:
        for m in scan.finditer(rx):
            if not WENT_BACK.search(text[max(0, m.start() - 12):m.start()]):
                add("return", m)
    out.sort(key=lambda e: (e["t"], e["kind"] != "return"))
    return out


def read_from(track, evs, start_w, first, formal, brand, names=()):
    """Follow a read from its opener to where it ends. Returns (end word, why, kinds of offer) or None."""
    t0 = track.words[start_w][0]
    keys = ({letters(brand)} if brand else set()) | set(names)
    strong, last, end_w, why, returned = set(), first["t_end"], None, "", False
    todo = [e for e in evs if e["w"] > first["w_end"] and e["t"] - t0 <= MAX_READ_S]
    lead = " ".join(x[2] for x in track.words[max(0, start_w - 80):start_w] if t0 - x[0] <= BREAK_BEFORE_S)
    in_break = bool(BREAK_RE.search(lead))

    pitch_w = track.sentence_end(first["w_end"]) + 1 if track.punctuated else first["w_end"] + 4
    selling = bool(keys) and "sponsor" in first["text"].lower() + ("sponsor" if formal else "") and any(names_brand(track, k, keys) for k in range(pitch_w, len(track.words))
                                 if track.words[k][0] - first["t_end"] <= PITCH_STARTS_S)
    if keys and not selling and not track.punctuated and "sponsor" in first["text"].lower() + ("sponsor" if formal else ""):
        # Without full stops "brought to you by Acme. Acme is..." has no sentence end to look past: count both.
        near = range(max(0, first["w"] - NAME_NEAR_W), min(len(track.words), first["w_end"] + NAME_NEAR_W))
        selling = sum(names_brand(track, k, keys) for k in near) >= 2
    if selling and TEASE.search(" ".join(x[2] for x in track.words[first["w_end"] + 1:first["w_end"] + 25])):
        selling = False

    def closes(e):
        """Does e end a long read that began selling right after its opener: an offer or thanks beside the brand's name?"""
        return (selling and e["kind"] in ("offer", "thanks") and e["sub"] != "domain" and
                any(names_brand(track, k, keys) for k in range(max(0, e["w"] - 25), min(len(track.words), e["w_end"] + 12))))

    def goes_on(e):
        """The silence before e is inside the read: e, or what follows it before the show returns, is the same brand's
        link, or the show said it was taking a break and has not come back."""
        said = [x[0] for x in track.words[w:e["w"] + 1] if x[0] >= last] if keys else []
        named_at = [last] + [t for k, t in enumerate(said) if names_brand(track, w + k, keys)] + [e["t"]]
        if e["kind"] in ("offer", "thanks") and len(named_at) > 3 and max(b - a for a, b in zip(named_at, named_at[1:])) <= BACK_GAP_S:
            return True
        for f in todo[todo.index(e):]:
            if f["kind"] == "return" or e["t"] - last > SAME_READ_S or f["t"] - last > SAME_READ_S:
                return False
            if f["kind"] == "offer" and f["sub"] in ("link", "domain"):
                name = letters(domain_name(f["text"]))
                if in_break or any(len(k) >= 4 and name and (k.startswith(name) or name.startswith(k)) for k in keys):
                    return True
        return False
    w = first["w_end"] + 1
    for e in todo + [None]:
        if e is not None and e["kind"] == "weak" and not strong:
            if e["t"] - last <= GAP_BEFORE_OFFER_S:
                last = max(last, e["t_end"])   # still selling
            continue
        # Brand mentions keep a read alive between its opener and its first offer.
        stop = e["w"] if e else len(track.words)
        while w < stop and track.words[w][0] - t0 <= MAX_READ_S:
            if track.words[w][0] - last > (GAP_AFTER_OFFER_S if strong else GAP_BEFORE_OFFER_S):
                break
            if keys and names_brand(track, w, keys):
                if strong and track.words[w][0] - last <= 8.0:
                    end_w = max(end_w, track.sentence_end(w))
                    last = track.words[w][1]
                elif not strong:
                    last = track.words[w][1]
            w += 1
        if e is None:
            break
        if e["kind"] == "return":
            near = e["t"] - last <= (RETURN_AFTER_OFFER_S if strong else GAP_BEFORE_OFFER_S)
            if near and (strong or formal) and e["t"] - t0 >= 5.0:
                end_w, why, returned = e["w"] - 1, f"back to the show at {e['text']!r}", True
            if near or strong:
                break
            continue
        if e["t"] - last > (GAP_AFTER_OFFER_S if strong else GAP_BEFORE_OFFER_S) and not (goes_on(e) if strong else closes(e)):
            if selling and not strong:
                continue
            break
        if e["kind"] == "open":
            if e["sub"] == "formal" and (strong or formal) and e["t"] - t0 > 12.0:
                end_w, why, returned = track.sentence_start(e["w"]) - 1, "the next read opens", True
                break
            continue
        if e["sub"] == "domain" and not strong and e["t"] - first["t_end"] < NAMED_IN_OPENER_S:
            keys.add(letters(domain_name(e["text"])))
            last = max(last, e["t_end"])
        elif e["kind"] in ("offer", "thanks"):
            strong.add(e["sub"] or "thanks")
            if e["sub"] in ("link", "domain"):
                name = letters(domain_name(e["text"]))
                if name:
                    keys.add(name)
            last = max(last, e["t_end"])
            end_w = max(end_w or 0, track.sentence_end(e["w_end"]))
            why = f"last offer {e['text']!r}"
        elif strong and e["t"] - last <= 8.0:
            last = e["t_end"]
            end_w = max(end_w, track.sentence_end(e["w_end"]))
        w = max(w, e["w_end"] + 1)
    if end_w is None or end_w <= start_w:
        return None
    if not returned and not strong - {"domain", "thanks"} and not ("domain" in strong and (formal or "thanks" in strong)):
        return None
    return end_w, why, strong


def back_index(track, w):
    k = w
    while k > 0 and track.words[w][0] - track.words[k - 1][0] <= BACK_MAX_S:
        k -= 1
    return k


def back_to_brand(track, w, keys):
    """The earliest mention of the brand in the unbroken run of mentions that leads to word w."""
    first, t = w, track.words[w][0]
    k = w - 1
    while k >= 0 and t - track.words[k][0] <= BACK_GAP_S and track.words[w][0] - track.words[k][0] <= BACK_MAX_S:
        if names_brand(track, k, keys):
            first, t = k, track.words[k][0]
        k -= 1
    return first


def heard_twice(track, w, step):
    """Captions without capitals: the one or two words beside an opener (from w, going by step) that are said again near it
    and nowhere else, as an everyday word would be."""
    if track.cased:
        return set()
    k = w
    while 0 <= k < len(track.words) and abs(k - w) < 3 and letters(track.words[k][2]) in SKIP_WORDS | HINDI_SMALL:
        k += step
    if not 0 <= k < len(track.words) or not 0 <= k + step < len(track.words):
        return set()
    one, other = letters(track.words[k][2]), letters(track.words[k + step][2])
    t, out = track.words[k][0], set()
    for name in (one, other + one if step < 0 else one + other):
        if len(name) >= 4 and not {name, one, other} & (SKIP_WORDS | HINDI_SMALL):
            said = [abs(track.words[j][0] - t) for j in range(len(track.words)) if names_brand(track, j, {name})]
            if len(said) >= 3 and max(said) <= MAX_READ_S * 2:
                out.add(name)
    return out


def sponsor_names(track, evs, e, hinted):
    """What the sponsor of opener e is called: a name from the description said beside it, the name in the next
    opener of the same breath ("today's sponsor, since this video is brought to you by Acme"), or, without capitals,
    the words around it that keep coming back."""
    near = range(max(0, e["w"] - NAME_NEAR_W), min(len(track.words), e["w_end"] + NAME_NEAR_W))
    names = {h for h in hinted if any(names_brand(track, k, {h}) for k in near)}
    name_first = bool(NAME_FIRST.match(e["text"]))
    for f in evs:
        if f["kind"] == "open" and 0 <= f["w"] - e["w"] <= NAME_NEAR_W:
            names.add(letters(brand_after(track, f["w_end"] + 1) or spoken_brand(track, f["w_end"] + 1)))
            if not name_first:
                names |= heard_twice(track, f["w_end"] + 1, 1)
    if name_first:
        names |= heard_twice(track, e["w"] - 1, -1)
    return {n for n in names if len(n) >= 4}


def site_names(track, evs, start_w, end_w):
    """Capitalized names in a read that its own link spells out: "Acme's" for acmetools.com."""
    sites = {letters(domain_name(f["text"])) for f in evs if start_w <= f["w"] <= end_w and f["sub"] in ("link", "domain")}
    said = {letters(re.sub(r"['’]s\b.*$", "s", x[2])) for x in track.words[start_w:end_w + 1] if x[2][:1].isupper()}
    return {n for n in said if len(n) >= 5 and n not in SKIP_WORDS and any(d.startswith(n) for d in sites)}


def lead_in(track, evs, e, keys, floor):
    """Where a read that says who sponsors it only at opener e began: the first mention in the run that leads there.
    A name the show had already used before that run is its topic, and a run that never sells is the show using it."""
    w, keys = e["w"], {k for k in keys if len(k) >= 4}
    said = track.text[track.at[track.sentence_start(w) if track.punctuated else max(0, w - 14)]:track.at[w]]
    if not keys or e["sub"] == "formal" or SIGNPOST.search(said):
        return w
    first = back_to_brand(track, w, keys)
    if first == w or first <= floor or any(names_brand(track, k, keys) for k in range(first - 1)):
        return w

    def sells(k):
        at = track.at[k]
        return names_brand(track, k, keys) and (PRAISE.search(track.text[max(0, at - 40):at]) or EXPLAIN.search(track.text[at:at + 60]))
    if not any(f["kind"] in ("weak", "offer") and first <= f["w"] < w for f in evs) and not any(sells(k) for k in range(first, w)):
        return w
    return max(floor, track.sentence_start(first))


def new_name(track, w):
    """A capitalized name said at least twice in the lead-up to word w and nowhere else: a read that never says
    "sponsor" still keeps naming its product."""
    t, here = track.words[w][0], {}
    for k in range(w - 1, -1, -1):
        if t - track.words[k][0] > BACK_MAX_S:
            break
        bare = track.words[k][2].strip(",.?!:;\"'()")
        if bare[:1].isupper() and len(bare) >= 4 and bare.lower() not in SKIP_WORDS:
            here[letters(bare)] = here.get(letters(bare), 0) + 1
    best = [(n, k) for k, n in here.items() if n >= 2 and len(k) >= 4 and
            sum(1 for x in track.words if letters(x[2]) == k and not t - BACK_MAX_S <= x[0] <= t + 30) == 0]
    return max(best)[1] if best else ""


def section_word(track, a, b, end):
    """What the sponsor sells, if the stretch from its introduction (words a to b) to its offer (up to word end) is about
    it: a word said with the introduction, over and over right after it, at the offer again, and hardly anywhere else.
    A disclosure followed by the video, and its read later, has none."""
    said = [letters(w[2]) for w in track.words]
    t0, t1 = track.words[b][1], track.words[end][1]
    for x in dict.fromkeys(said[b + 1 if b - a < 3 else a:b + 9]):
        if len(x) < 5 or x.startswith("sponsor") or x in HINDI_SMALL:
            continue
        at = [k for k, y in enumerate(said) if len(y) >= 5 and (y.startswith(x) or x.startswith(y))]
        inside = [k for k in at if a <= k <= end]
        soon = sum(1 for k in inside if 0 < track.words[k][0] - t0 <= 75)
        if soon >= 3 and len(inside) >= 5 and len(inside) >= 0.7 * len(at) and t1 - track.words[inside[-1]][0] <= 40:
            return x
    return ""


def segment(track, start_w, end_w, brand, evidence, reason, action):
    return {"start": round(track.words[start_w][0], 2), "end": round(track.words[end_w][1], 2),
            "start_line": track.line_of[start_w], "end_line": track.line_of[end_w], "category": "sponsor", "style": "read",
            "brand": brand[:80], "confidence": 0.95 if action == "skip" else 0.8, "evidence": evidence[:300],
            "reason": reason[:500], "action": action, "source": "script"}


def find(lines, terms=(), brands=(), creator="", unsure=None, confirmed=()):
    """Sponsor segments in the transcript, in order. terms / brands: what the description names as sponsors.
    unsure (a list) receives the (start, end) of each offer that is not proof enough alone; one in confirmed, spans a
    second reader called a sponsor's, becomes a skip."""
    track = Track(lines)
    if len(track.words) < 20:
        return []
    if any(b[0] - a[0] < MAX_READ_S for a, b in zip(track.words, track.words[MAX_READ_WORDS:])):
        return []
    evs, out, done = events(track), [], -1
    if len(evs) > MAX_EVENTS or sum(e["kind"] == "open" for e in evs) > MAX_OPENERS:
        return []
    own = letters(creator)
    hinted = {letters(t) for t in terms} | {letters(b) for b in brands}
    # "Seeds", from "Rootstock Seeds", does not lead back to the start of a read in a gardening video: a hint also
    # said in lower case is not followed.
    # ... unless that is how its address is spelled out ("acme dot com").
    address = re.compile(r"\W*(?:\w+ )?(?:dot|com|slash)\b", re.I)
    lower = {letters(w[2]) for k, w in enumerate(track.words) if w[2][:1].islower() and
             not address.match(" ".join(x[2] for x in track.words[k + 1:k + 3]))} if track.punctuated else set()
    hinted = {h for h in hinted if len(h) >= 4 and h not in own}
    # Nor is a discount code: "GARDENJO" sounds like "garden".
    codes = {letters(m.group(1)) for m in re.finditer(r"\bcode (\S{4,40})", track.text, re.I)} - {letters(b) for b in brands}
    followed = hinted - lower - codes

    def named(brand, a, b):
        """Prefer the description's spelling: captions mishear names."""
        said = letters(brand)
        inside = letters(" ".join(w[2] for w in track.words[a:b + 1]))
        for x in brands:
            if letters(x) in own or f"code {x}".lower() in track.text.lower():
                continue
            if (not said and letters(x) in inside) or (said and difflib.SequenceMatcher(None, said, letters(x)).ratio() >= 0.6):
                whole = brand and all(letters(p) in {letters(b) for b in brands} for p in brand.split())   # "Blue Thread Foundation"
                return brand if whole else x
        if brand:
            return brand
        return domain_name(" ".join(w[2] for w in track.words[a:b + 1])).capitalize()

    sponsors, searches = set(), 0
    for i, e in enumerate(evs):
        if e["kind"] != "open" or e["w"] <= done:
            continue
        start_w = max(done + 1, track.sentence_start(e["w"]))
        formal = e["sub"] == "formal"
        brand = brand_after(track, e["w_end"] + 1) or brand_before(track, e["w"]) or spoken_brand(track, e["w_end"] + 1)
        searches += 1
        names = sponsor_names(track, evs[i:i + 40], e, followed) if searches <= NAME_SEARCHES else set()
        got = read_from(track, evs, start_w, e, formal, brand, names)
        quote = " ".join(w[2] for w in track.words[start_w:start_w + 24])
        if got is None:
            sponsors |= names
            if formal or re.search(r"sponsor", e["text"], re.I) and re.search(r"this|today", e["text"], re.I):
                end_w = track.sentence_end(e["w_end"])
                out.append(segment(track, start_w, end_w, named(brand, start_w, end_w), quote, "sponsor named, no offer follows", "show"))
                done = end_w
            continue
        end_w, why, kinds = got
        if PRODUCT_OPEN.match(e["text"]):
            around = " ".join(w[2] for w in track.words[max(0, start_w - 12):end_w + 1])
            if OWN.search(around) or OWNER.search(around) or own and letters(brand) and (letters(brand) in own or own in letters(brand)):
                continue
        if searches <= NAME_SEARCHES:
            start_w = min(start_w, lead_in(track, evs, e, {letters(brand)} | names | site_names(track, evs, start_w, end_w), done + 1))
        out.append(segment(track, start_w, end_w, named(brand, start_w, end_w), quote,
                           f"opens with {e['text']!r}; {', '.join(sorted(kinds)) or 'no offer'}; {why}", "skip"))
        done = end_w

    # Reads with no opener: an offer that names a sponsor from the description, or thanks one by name at its end.
    taken = [(s["start"], s["end"]) for s in out if s["action"] == "skip"]
    for i, e in enumerate(evs):
        if e["kind"] not in ("offer", "thanks") or e["sub"] in ("domain", "terms") or any(a - 1 <= e["t"] <= b + 1 for a, b in taken):
            continue
        group = [e]
        for f in evs[i + 1:]:
            if f["kind"] in ("offer", "thanks") and f["t"] - group[-1]["t_end"] <= GAP_AFTER_OFFER_S:
                group.append(f)
            elif f["kind"] == "return" or f["t"] - group[-1]["t_end"] > GAP_AFTER_OFFER_S:
                break
        a, b = e["w"], group[-1]["w_end"]
        returns = any(f["kind"] == "return" and 0 <= f["t"] - group[-1]["t_end"] <= RETURN_SOON_S for f in evs[i + 1:])
        kinds = {g["sub"] or "thanks" for g in group}
        # A plug can directly follow the show's own Patreon: for a second opinion that alone does not rule it out.
        pitch = " ".join(w[2] for w in track.words[track.sentence_start(a):b + 1])
        before = re.sub("patreon", "", " ".join(w[2] for w in track.words[max(0, a - 120):a]), flags=re.I)
        ask = bool({"code", "percent", "trial"} & kinds) and not any(rx.search(x) for rx in (OWN, OWNER) for x in (pitch, before))
        agreed = ask and any(x <= e["t"] and group[-1]["t_end"] <= y for x, y in confirmed)
        doubt = (e["t"], group[-1]["t_end"])
        if e["kind"] == "offer" and OWN.search(" ".join(w[2] for w in track.words[max(0, a - 45):a])) and not agreed:
            if ask and unsure is not None:
                unsure.append(doubt)
            continue
        near = " ".join(w[2] for w in track.words[max(0, a - 60):min(len(track.words), b + 25)])
        domain = letters(next((d for d in (domain_name(g["text"]) for g in group) if d), ""))
        thanked = next((letters(brand_after(track, g["w"] + 1)) for g in group if g["kind"] == "thanks"), "")
        keys = {k for k in (domain, thanked) if len(k) >= 4 and k not in own and own not in (k,)} | followed | (sponsors - {own})
        said = letters(near)
        from_description = any(h in said for h in hinted)
        # A pitch that never says "sponsor": the site it sends you to was already being talked up by name.
        site = domain if len(domain) >= 4 and domain not in own and not (own and own in domain) else ""
        pitched = site and sum(names_brand(track, k, {site}) for k in range(max(0, a - 220), a)) >= 2
        if OWN.search(near) and "thanks" not in kinds and not agreed:
            if ask and unsure is not None:
                unsure.append(doubt)
            continue
        if not ("thanks" in kinds or (from_description or pitched and {"code", "percent", "trial"} & kinds) and len(kinds) >= 2 or {"code", "percent"} <= kinds and ({"link", "description", "qr"} & kinds or returns)) and not agreed:
            if ask and unsure is not None:
                unsure.append(doubt)
            continue
        if not any(k in said for k in keys):
            keys.add(new_name(track, a))
        first = track.sentence_start(back_to_brand(track, a, keys)) if keys else track.sentence_start(a)
        if "code" in kinds:   # "let me show you something": a product shown, never called a sponsor, and sold with a code
            shown = [m for m in SHOW_YOU_RE.finditer(track.text, track.at[back_index(track, a)], track.at[a])]
            if shown:
                first = min(first, track.sentence_start(track.word(shown[-1].start())))
        first = max(first, next((j + 1 for j in range(a, -1, -1) if any(track.words[j][0] <= x[1] and track.words[j][1] > x[0] for x in taken)), 0))
        got = read_from(track, evs, first, {**e, "w_end": a - 1, "t_end": e["t"]}, True, "")
        end_w = got[0] if got else track.sentence_end(b)
        if any(track.words[first][0] < y and track.words[end_w][1] > x for x, y in taken):
            continue
        quote = " ".join(w[2] for w in track.words[a:a + 24])
        seg = segment(track, first, end_w, named("", first, end_w), quote, f"no opener; {', '.join(sorted(kinds))}" + (f"; {got[1]}" if got else ""), "skip")
        before = next((s for s in out if s["action"] == "skip" and 0 <= seg["start"] - s["end"] < 1.0), None)
        if before and (letters(before["brand"]) == letters(seg["brand"]) or not seg["brand"]):
            before.update(end=seg["end"], end_line=seg["end_line"], reason=f"{before['reason']}; goes on: {seg['reason']}"[:500])
            taken.append((seg["start"], seg["end"]))
            continue
        out.append(seg)
        taken.append((seg["start"], seg["end"]))
    skips = [s for s in out if s["action"] == "skip"]
    out = [s for s in out if s["action"] == "skip" or not any(s["start"] < k["end"] and k["start"] < s["end"] for k in skips)]
    out.sort(key=lambda s: s["start"])
    starts = [w[0] for w in track.words]
    for s, n in list(zip(out, out[1:])):
        if s["action"] == "skip" and s["end"] - s["start"] >= INTRODUCTION_S or n["action"] != "skip" or not 0 < n["start"] - s["end"] <= MAX_SECTION_S or TEASE.search(s["evidence"]):
            continue
        a, b, end = (bisect.bisect_left(starts, t - 0.005) for t in (s["start"], s["end"], n["end"]))
        if letters(s["brand"]) and letters(n["brand"]) and letters(s["brand"]) != letters(n["brand"]):
            continue
        if section_word(track, a, max(a, b - 1), min(end, len(starts)) - 1):
            brand = s["brand"] or n["brand"] or (brands[0] if len(brands) == 1 else "")
            section = {**s, "end": n["start"], "end_line": max(s["end_line"], n["start_line"] - 1), "brand": brand, "action": "show",
                       "confidence": 0.8, "reason": "sponsored section: its sponsor's offer closes it"}
            if s["action"] == "skip":
                section.update(start=s["end"], start_line=s["end_line"])
                s["brand"] = brand
                out.append(section)
            else:
                s.update(section)
    return sorted(out, key=lambda s: s["start"])
