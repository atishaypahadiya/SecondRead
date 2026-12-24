"""Ads already skipped on this machine, remembered by their wording: sponsors send the same script to many videos.

Only wording counts. A sponsor's name is also said in ordinary talk about the company, so a name alone does nothing here.
"""
import threading

import adscript

RUN = 7                  # words in a row; shorter runs are everyday speech
EDGE_WORDS = 9           # a passage this long carries a skip over its edge
EDGE_S = 10.0
NEW_WORDS = 25           # ... and one this long is an ad by itself
NEW_S = 8.0


def spoken(lines, start=float("-inf"), end=float("inf")):
    out = []
    for l in lines:
        for w in l.get("words") or [[l["start"], l["end"], l["text"]]]:
            said = adscript.letters(str(w[2]))
            if said and start - 0.05 <= w[0] < end:
                out.append((float(w[0]), float(w[1]), said, str(w[2])))
    return out


def runs_of(lines, start, end):
    said = [w[2] for w in spoken(lines, start, end)]
    return {" ".join(said[k:k + RUN]) for k in range(len(said) - RUN + 1)}


class Memory:
    def __init__(self):
        self.lock = threading.Lock()
        self.seen = {}      # run of words -> the videos whose ads had it
        self.videos = {}    # video -> its runs
        self.wrong = set()  # runs in a skip the user reported as wrong

    def learn(self, video_id, lines, spans):
        """Replace what is remembered of this video's ads."""
        runs = set().union(*(runs_of(lines, a, b) for a, b in spans))
        with self.lock:
            for r in self.videos.pop(video_id, ()):
                self.seen[r].discard(video_id)
                if not self.seen[r]:
                    del self.seen[r]
            if runs:
                self.videos[video_id] = runs
            for r in runs:
                self.seen.setdefault(r, set()).add(video_id)

    def distrust(self, lines, start, end):
        """Never act on this wording again, whichever video it was learned from."""
        runs = runs_of(lines, start, end)
        with self.lock:
            self.wrong |= runs

    def passages(self, video_id, words):
        """(first, last) word of each passage heard in another video's ad."""
        out = []
        with self.lock:
            for k in range(len(words) - RUN + 1):
                run = " ".join(w[2] for w in words[k:k + RUN])
                if run not in self.wrong and self.seen.get(run, set()) - {video_id}:
                    if out and k <= out[-1][1] + 1:
                        out[-1][1] = k + RUN - 1
                    else:
                        out.append([k, k + RUN - 1])
        return out


def before_return(words):
    """The words up to where the show comes back: an old skip that ran over taught its "all right, welcome back" too."""
    text, at = "", []
    for w in words:
        at.append(len(text))
        text += adscript.plain(w[3]) + " "
    cuts = [m.start() for rx in (adscript.RETURN_RE, adscript.SENTENCE_RETURN_RE) for m in [rx.search(text)] if m]
    return [w for w, p in zip(words, at) if not cuts or p < min(cuts)]


def improve(memory, video_id, lines, skips):
    """(edges, new): {index of a skip: (start, end)} for skips whose ad wording runs on past an edge, and the (start, end)
    of passages that are an ad no skip touches."""
    words, edges, new = spoken(lines), {}, []
    for first, last in memory.passages(video_id, words):
        a, b = words[first][0], words[last][1]
        near = [k for k, s in enumerate(skips) if a <= s[1] + 1.5 and b >= s[0] - 1.5]
        if not near:
            kept = before_return(words[first:last + 1])
            if len(kept) >= NEW_WORDS and kept[-1][1] - a >= NEW_S:
                new.append((a, kept[-1][1]))
            continue
        if last - first + 1 < EDGE_WORDS:
            continue
        for k in near:
            s0, s1 = edges.get(k, skips[k])
            floor = max([s[1] for s in skips if s[1] <= skips[k][0]], default=0.0)
            ceiling = min([s[0] for s in skips if s[0] >= skips[k][1]], default=float("inf"))
            if s0 - EDGE_S <= a < s0 and a >= floor:
                s0 = a
            tail = before_return([w for w in words[first:last + 1] if w[0] >= s1 - 0.35])
            if tail and s1 < tail[-1][1] <= s1 + EDGE_S:
                s1 = min(tail[-1][1], ceiling)
            if (s0, s1) != tuple(skips[k]):
                edges[k] = (s0, s1)
    return edges, new
