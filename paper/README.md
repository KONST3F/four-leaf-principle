# Building the manuscript

Run `tectonic main.tex` here. Tectonic runs the bibliography automatically and makes `main.pdf`. The checked build uses Tectonic `0.17.0+20260731` with resources from the v33 bundle. If the required files are cached, use the following reproducible command with that engine and bundle.

```sh
SOURCE_DATE_EPOCH=1796428800 tectonic --only-cached --untrusted main.tex
```

In PowerShell the equivalent is

```powershell
$env:SOURCE_DATE_EPOCH = '1796428800'
tectonic --only-cached --untrusted main.tex
```

Set `TECTONIC_CACHE_DIR` if the resource cache is in a nondefault location. The cache and all temporary logs stay outside the source package.

[Main source](main.tex) · [Bibliography](references.bib) · [Formal correspondence](LEAN-CORRESPONDENCE.md)
