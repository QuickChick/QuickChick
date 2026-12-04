# QuickChick builds with dune; these targets are shortcuts for it.
.PHONY: all install uninstall test tests coqdoc clean

# Extra dune options, e.g. make DUNEFLAGS=-j2
DUNEFLAGS ?=

all:
	dune build $(DUNEFLAGS) @install

install:
	dune build $(DUNEFLAGS) @install
	dune install coq-quickchick

uninstall:
	dune uninstall coq-quickchick

test tests:
	dune runtest $(DUNEFLAGS)

coqdoc:
	dune build $(DUNEFLAGS) src/QuickChick.html

clean:
	dune clean

publish%:
	opam publish --packages-directory=released/packages \
		--repo=coq/opam-coq-archive --tag=v$* -v $* QuickChick/QuickChick
