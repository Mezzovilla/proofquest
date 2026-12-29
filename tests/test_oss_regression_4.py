from pathlib import Path

import pytest

from proofquest.game_model import Game, World
from proofquest.generator import write_game


def _tree(root):
    return {p.relative_to(root): p.read_bytes() for p in root.rglob("*") if p.is_file()}


def test_regenerate_after_world_rename(tmp_path, monkeypatch):
    world = World("Old", "First world", "")
    game = Game("Toy", "", "en", [world], [], [], [], "leanprover/lean4:v4.24.0")
    out = tmp_path / "game"
    written = write_game(game, out)
    levels = out / "Game/Levels"
    notes = levels / "Notes.lean"
    notes.write_text("-- keep me")
    original = _tree(out)
    assert write_game(game, out) == written
    assert _tree(out) == original

    world.world_id = "New"
    write = Path.write_text

    def fail_late(path, *args, **kwargs):
        if path.name == "README.md":
            raise OSError("write interrupted")
        return write(path, *args, **kwargs)

    with monkeypatch.context() as patch:
        patch.setattr(Path, "write_text", fail_late)
        with pytest.raises(OSError, match="write interrupted"):
            write_game(game, out)
    assert _tree(out) == original

    current = write_game(game, out)
    assert levels / "New.lean" in current
    assert not (levels / "Old.lean").exists()
    assert notes.read_text() == "-- keep me"
    assert len(current) == len(written)
    updated = _tree(out)
    assert write_game(game, out) == current
    assert _tree(out) == updated
