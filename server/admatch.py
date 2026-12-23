"""The same matches as rx.finditer(text), without trying every rule at every character of a long transcript.

Most rules can only begin with one of a few strings, so they are tried only where one of those strings stands. The
strings are worked out from the regex itself: a new rule needs no hint. They may allow too much, never too little, and
a rule that cannot be read this way is searched the plain way.
"""
import collections
import functools
import re

try:
    from re import _parser as sre       # private, and moved before: without it every rule is searched the plain way
except ImportError:
    sre = None

HEAD = 4            # characters of a rule's beginning that are looked up
INSIDE = 8          # ... and of a string that must occur further on
MAX_STRINGS = 400   # a rule with more beginnings than this is cut to shorter ones
MAX_RANGE = 40
WORD_START = re.compile(r"\b\w")
ANYTHING = object()


@functools.lru_cache(maxsize=4096)
def fold(c):
    """One character for all that a rule may take for each other: every case of a letter, every digit, every space."""
    if c.isdecimal():
        return "0"
    if c.isspace():
        return " "
    return c.lower()[0].upper()[0].lower()[0]    # there and back: "ſ" is an s and "K" a k only in upper or lower case


def folded(text):
    return text.translate({ord(c): fold(c) for c in set(text)})


def one_of(items):
    """The folded characters a class [...] takes, or ANYTHING."""
    got = set()
    for op, arg in items:
        if op is sre.LITERAL:
            got.add(fold(chr(arg)))
        elif op is sre.RANGE and arg[1] - arg[0] < MAX_RANGE:
            got.update(fold(chr(c)) for c in range(arg[0], arg[1] + 1))
        elif op is sre.CATEGORY and arg is sre.CATEGORY_DIGIT:
            got.add("0")
        elif op is sre.CATEGORY and arg is sre.CATEGORY_SPACE:
            got.add(" ")
        else:
            return ANYTHING
    return got


def grow(starts, seq, size):
    """starts: {(at a word start, string, may still grow)}. The same after the regex items in seq have matched."""
    for op, arg in seq:
        done = {s for s in starts if not s[2]}
        live = starts - done
        if not live:
            break
        if op is sre.LITERAL or op is sre.IN:
            chars = one_of([(op, arg)] if op is sre.LITERAL else arg)
            if chars is ANYTHING or len(live) * len(chars) > MAX_STRINGS:
                live = {(b, s, False) for b, s, _ in live}
            else:
                live = {(b, s + c, len(s) + 1 < size) for b, s, _ in live for c in chars}
        elif op is sre.AT:
            if arg is sre.AT_BOUNDARY:
                live = {(b or not s, s, True) for b, s, _ in live}
        elif op is sre.ASSERT or op is sre.ASSERT_NOT:
            if op is sre.ASSERT_NOT and arg[0] < 0 and not_after_word(arg[1]):
                live = {(b or not s, s, True) for b, s, _ in live}
        elif op is sre.SUBPATTERN:
            if arg[1] & re.ASCII:
                raise ValueError("another meaning of \\b")
            live = grow(live, arg[3], size)
        elif op is sre.BRANCH:
            live = set().union(*(grow(live, branch, size) for branch in arg[1]))
        elif op is sre.MAX_REPEAT or op is sre.MIN_REPEAT:
            low, high, body = arg
            got, n = set() if low else set(live), 0
            while live and n < high:
                n += 1
                live = grow(live, body, size)
                if n >= low:
                    live = live - got
                    got |= live
            live = got
        else:
            live = {(b, s, False) for b, s, _ in live}
        starts = done | live
        if len(starts) > MAX_STRINGS:
            starts = {(b, s[:1], False) for b, s, _ in starts}
    return starts


def not_after_word(seq):
    """Whether the lookbehind (?<!...) rules out every word character."""
    if len(seq) != 1 or seq[0][0] is not sre.IN or (sre.NEGATE, None) in seq[0][1]:
        return False
    return any((sre.CATEGORY, c) in seq[0][1] for c in (sre.CATEGORY_WORD, sre.CATEGORY_NOT_SPACE))


def needed(seq):
    """Strings of which every match contains at least one, the most telling set found, or None."""
    sets = []
    for i, (op, arg) in enumerate(seq):
        got = {s for _, s, _ in grow({(False, "", True)}, seq[i:], INSIDE)}
        if "" not in got:
            sets.append(got)
        if op is sre.SUBPATTERN:
            sets.append(needed(arg[3]))
        elif op is sre.BRANCH:
            each = [needed(branch) for branch in arg[1]]
            sets.append(set().union(*each) if all(each) else None)
        elif (op is sre.MAX_REPEAT or op is sre.MIN_REPEAT) and arg[0]:
            sets.append(needed(arg[2]))
    return max(filter(None, sets), key=lambda s: (min(map(len, s)), -len(s)), default=None)


@functools.lru_cache(maxsize=None)
def plan(rx):
    """(beginnings at a word start, beginnings anywhere, strings needed); the first two are None if it may begin with anything."""
    if sre is None or rx.flags & re.ASCII:
        return None, None, None
    try:
        seq = list(sre.parse(rx.pattern, rx.flags))
        starts = grow({(False, "", True)}, seq, HEAD)
        if any(not s for _, s, _ in starts):
            return None, None, needed(seq)
    except Exception:       # a parser that changed under us costs speed, not matches
        return None, None, None
    # "ι" also stands for a combining mark, which is no word character
    at_word = {s for b, s, _ in starts if b and (s[0].isalnum() or s[0] == "_") and s[0] != "ι"}
    return at_word, {s for b, s, _ in starts if not (b and s in at_word)}, None


class Scan:
    """One text, looked up by many rules."""

    def __init__(self, text):
        self.text, self.folded = text, folded(text)
        self.letters = set(self.folded)
        self.found = {}
        self.words = collections.defaultdict(list)      # the text at a word start -> where
        for m in WORD_START.finditer(text):
            at = m.start()
            self.words[self.folded[at:at + HEAD]].append(at)
        self.longer = collections.defaultdict(list)     # its first characters -> the keys of words that begin so
        for key in self.words:
            for n in range(1, len(key) + 1):
                self.longer[key[:n]].append(key)

    def anywhere(self, s):
        if s not in self.found:
            at, got = self.folded.find(s) if self.letters.issuperset(s) else -1, []
            while at >= 0:
                got.append(at)
                at = self.folded.find(s, at + 1)
            self.found[s] = got
        return self.found[s]

    def finditer(self, rx):
        at_word, others, need = plan(rx)
        if at_word is None:
            if need is None or any(s in self.folded for s in need):
                yield from rx.finditer(self.text)
            return
        places = set()
        for s in at_word:
            for key in self.longer.get(s, ()):
                places.update(self.words[key])
        for s in others:
            places.update(self.anywhere(s))
        end = 0
        for at in sorted(places):
            if at >= end:
                m = rx.match(self.text, at)
                if m:
                    yield m
                    end = m.end()
