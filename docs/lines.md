# `make lines` — what one module brings in

```
make lines M=adequacy.Driven
    312  adequacy.Pushed.Search
     61  adequacy.Driven
    373  lines in 2 module(s) only adequacy.Driven brings in
```

Every module `Main` reaches only **through** the named one, with its line
count: what would go if that module did. A module something else uses too is
not charged to it, so a fact moved down to a shared module leaves the total.

Reach for it when a proof has a length budget, or before deciding whether an
alternative route is shorter.
