"""Reproduce the two constructions from short input data.

The first search uses an initial segment from a larger depth-first search.
It is intentionally incomplete. The second extends a listed Golomb ruler.
Each output can be checked directly by verify.py, independently of the search.
"""

from dataclasses import dataclass
from itertools import islice


@dataclass(frozen=True)
class Prefix:
    """Increasing marks beginning at zero, with three masks as in P864Steps."""

    marks: tuple = (0,)
    T: int = 1  # nonnegative differences
    U: int = 1  # B + B - B above the largest mark
    V: int = 1  # B + B + B - B above twice the largest mark

    def append(self, x):
        if x <= self.marks[-1] or (self.U >> x) & 1:
            raise ValueError(f"{x} does not extend {self.marks} as a Sidon set")
        T = self.T
        for y in self.marks:
            T |= 1 << (x - y)
        U = self.U | (T << x)
        V = self.V | (U << x)
        return Prefix(self.marks + (x,), T, U, V)

    def candidates(self, end):
        for x in range(self.marks[-1] + 1, end):
            if not (self.U >> x) & 1:
                yield self.append(x)

    def fold(self, D, midpoint=False):
        if 2 * self.marks[-1] >= D or (self.V >> D) & 1:
            raise ValueError("invalid reflection")
        if midpoint and (D % 2 or (self.U >> (D // 2)) & 1):
            raise ValueError("invalid midpoint")
        middle = [D // 2] if midpoint else []
        marks = list(self.marks) + middle + [D - x for x in reversed(self.marks)]
        return [x + 1 for x in marks]


def construct_27():
    def search(prefix):
        if (prefix.U >> 156) & 1 or (prefix.V >> 312) & 1:
            return
        if len(prefix.marks) == 13:
            yield prefix.fold(312, midpoint=True)
        else:
            for child in islice(prefix.candidates(156), 4):
                yield from search(child)

    prefix = Prefix()
    for x in (2, 10, 11, 15, 32):
        prefix = prefix.append(x)
    return next(search(prefix))


def construct_30():
    # https://www.feiri.de/ogr/nearopt14.html#k9, length 136
    ruler = (0, 1, 16, 29, 40, 47, 72, 77, 110, 113, 122, 130, 132, 136)
    prefix = Prefix()
    for y in reversed(ruler[:-1]):
        prefix = prefix.append(136 - y)
    for D in range(2 * 137 + 1, 410):
        for child in prefix.candidates((D + 1) // 2):
            if not (child.V >> D) & 1:
                return child.fold(D)
    raise RuntimeError("no valid extension")


if __name__ == "__main__":
    for marks in (construct_27(), construct_30()):
        print(f"N={max(marks)}, k={len(marks)}", marks)
