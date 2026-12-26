"""Two implementations of the heap rules and a finite tail certificate."""

from __future__ import annotations


def outcomes(a: int, size: int) -> bytearray:
    """Direct increasing-heap computation on 0 <= n < size. One means losing."""
    if a <= 0 or size < 0:
        raise ValueError("a must be positive and size nonnegative")
    loss = bytearray(size)
    for n in range(1, size):
        half = (n % 2 == 0)
        if n >= a or half:
            loss[n] = not (
                (n >= a and loss[n - a])
                or (n >= 2 * a and loss[n - 2 * a])
                or (half and loss[n // 2])
            )
    return loss


def move_oracle(a: int, size: int) -> bytearray:
    """Slower check that explicitly constructs the legal successor set."""
    if a <= 0 or size < 0:
        raise ValueError("a must be positive and size nonnegative")
    result = bytearray()
    for n in range(size):
        moves = {n - s for s in (a, 2 * a) if s <= n}
        if n and n % 2 == 0:
            moves.add(n // 2)
        result.append(bool(moves) and all(result[m] == 0 for m in moves))
    return result


def required_size(a: int, onset: int) -> int:
    """Number of entries needed by Misere.window_iff, including the shift."""
    return max(2 * onset, onset + 2 * a) + 6 * a


def check_window(a: int, onset: int, x: bytearray) -> tuple[int, int]:
    """Check the certificate and return both exception counts, in heap order.

    A mismatch with the next period and a mismatch with the eventual phase
    are different statistics. Both locate the same last exceptional heap.
    """
    if a <= 0 or onset < 0 or len(x) < required_size(a, onset):
        raise ValueError("invalid parameter or incomplete comparison window")
    p = 3 * a
    end = required_size(a, onset) - p
    if x[onset:end] != x[onset + p : end + p]:
        raise AssertionError((a, onset, "tail certificate failed"))
    if onset and x[onset - 1] == x[onset - 1 + p]:
        raise AssertionError((a, onset, "no last mismatch"))
    shift_count = sum(x[n] != x[n + p] for n in range(onset))
    base = ((onset + p - 1) // p) * p
    phase_count = sum(x[n] != x[base + n % p] for n in range(onset))
    return shift_count, phase_count
