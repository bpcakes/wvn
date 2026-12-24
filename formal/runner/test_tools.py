"""Test local provider discovery without depending on the host's packages."""

import os
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).resolve().parents[2]))
from formal.runner import homebrew_executable, interop, openssl, tlc


class ToolDiscovery(unittest.TestCase):
    def setUp(self):
        work = tempfile.TemporaryDirectory()
        self.addCleanup(work.cleanup)
        self.root = Path(work.name).absolute() / "tool prefix"
        self.path = self.root / "bin"
        self.path.mkdir(parents=True)
        self.jar = self.root / "model.jar"
        self.jar.touch()
        settings = patch.dict(
            os.environ, {"PATH": str(self.path), "TLA2TOOLS_JAR": str(self.jar)}, clear=True
        )
        settings.start()
        self.addCleanup(settings.stop)

    def install(self, rel):
        exe = self.root / rel
        exe.parent.mkdir(parents=True, exist_ok=True)
        exe.touch()
        exe.chmod(0o700)
        return str(exe)

    def test_interop_timeout_cleans_child_scratch(self):
        def interrupted(command, *, env, timeout, **kwargs):
            work = Path(env["TMPDIR"])
            self.assertTrue(work.is_dir())
            self.assertNotEqual(work, self.root)
            child = work / "unfinished"
            child.mkdir()
            (child / "partial").write_bytes(b"partial vector")
            pending.append(child)
            raise subprocess.TimeoutExpired(command, timeout)

        pending = []
        with (
            patch.object(interop, "vector_runtime", return_value=(["python"], {"TMPDIR": str(self.root)})),
            patch.object(interop.subprocess, "run", interrupted),
            self.assertRaises(subprocess.TimeoutExpired),
        ):
            interop.prepared.__wrapped__()
        self.assertEqual(len(pending), 1)
        self.assertFalse(pending[0].parent.exists())
        self.assertTrue(self.root.is_dir())

    def test_path_only(self):
        self.assertIsNone(homebrew_executable("openssl@4", "openssl"))
        command = self.install("bin/openssl")
        self.assertEqual(openssl(), command)

    def test_discovered_prefix_and_overrides(self):
        self.install("bin/brew")
        tls = self.install("opt/openssl@4/bin/openssl")
        jdk = self.install("opt/openjdk/bin/java")
        self.install("bin/openssl")
        self.assertEqual(openssl(), tls)
        with patch("formal.runner.tlc.MISE", self.root / "empty"):
            self.assertEqual(tlc.tools(), (jdk, str(self.jar)))
        os.environ["OPENSSL"] = self.install("custom/openssl")
        os.environ["JAVA"] = self.install("custom/java")
        self.assertEqual(openssl(), os.environ["OPENSSL"])
        self.assertEqual(tlc.tools(), (os.environ["JAVA"], str(self.jar)))

    def test_provided_prefix_without_brew(self):
        tls = self.install("opt/openssl@4/bin/openssl")
        os.environ["HOMEBREW_PREFIX"] = str(self.root)
        self.assertEqual(openssl(), tls)
        os.environ["OPENSSL"] = str(self.root / "missing")
        with self.assertRaises(RuntimeError):
            openssl()


if __name__ == "__main__":
    unittest.main()
