"""Print candidate rows only. SeptRange.cover_checked verifies all of them in Lean."""
scale = 100_000_000

def propose(left):
    # y / scale is a rational upper bound for h_(357/50)(left/scale).
    c = 307 * (scale - left) * scale
    rhs = (scale - left)**357 * c**50
    low, high = -1, 7 * scale
    while low + 1 < high:
        y = (low + high) // 2
        if max(c - 357 * left * y, 0)**50 * scale**357 <= rhs:
            high = y
        else:
            low = y
    right = min(scale, 2 * scale * (5 * scale)**5 // (5 * scale + high)**5)
    if right <= left:
        raise RuntimeError("Insufficient precision")
    return right, high

def cells():
    left = scale // 16
    while left < scale:
        right, y = propose(left)
        yield f"({right},{y})"
        left = right

if __name__ == "__main__":
    rows = list(cells())
    print(",\n".join("  " + ", ".join(rows[i:i+4]) for i in range(0, len(rows), 4)))


