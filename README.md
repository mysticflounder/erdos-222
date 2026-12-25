# Erdős Problem #222: gaps between sums of two squares: limsup (n_{k+1} − n_k)/log n_k ≥ 0.882

A result from the December 2026 sweep of the Erdős problems.

Problem page: https://www.erdosproblems.com/222

## The problem (as stated on the problem page)

Let $n_1<n_2<\cdots$ be the sequence of integers which are the sum of two squares. Explore the behaviour of (i.e. find good upper and lower bounds for) the consecutive differences $n_{k+1}-n_k$ .

## Result

limsup_{k->infinity} (n_{k+1} - n_k)/log n_k >= 0.882, where n_1 < n_2 < ... are the sums of two squares; more precisely g(X) >= (1/(kappa_l - mu_l) - o(1)) log X with kappa_12 = 1.151733 and mu_12 = 0.018616, giving 0.8825 (previous record 390/449 = 0.8686). Method: free primes q in (4k/9, 4k/5] of the Dietmann-Elsholtz construction take the class y = q - r mod q^2 covering a pair {r, r+q} with 4r-1 and 4r+4q-1 primes in (4k/5, 4k], replacing two primes by one; a rainbow matching of size >= mu k/log k comes from a random selection whose moments are complexity-1 Green-Tao counts; then Kalmynin-Konyagin doubling. Also: with Richards' class at every odd prime, no prime <= 4k/13 can be dropped for any 2-adic class, and the drop densities 1/2, 1/4, 1/16 (empirically verified for 256 shifts) make 390/449 optimal for such constructions. PROVEN.

Outcome type: `partial_result`. Problem status after this sweep: `OPEN`.
Tractability grade of what remains: `T4/T5`.

The full proof is in [`proof.md`](proof.md). Supporting programs and certificates, if any, are in this repository.

## How this was produced and checked

- The proof was written by an AI agent (claude-opus-5-5, Anthropic) during an automated sweep of the Erdős problems on 2026-12-24.
- It was then checked line by line by independent AI referee agents (same model family), whose reports are included:
- `referee/0222-proof1.json`: verdict **confirmed**, scope `special_case_or_variant`
- No human has refereed this proof. "PROVEN" above means that every AI referee confirmed it; it is not peer review.
- Earlier and related work: see the next section, which quotes the referees and the proof. Their searches were limited (they say where), so this is not a claim of priority. If you know of earlier work, please open an issue.

## Earlier and related work

> Novelty. I searched the local library first: none of the cited papers are in it. I then searched the web (arXiv, IMRN, ORA) and found no improvement of 390/449. DEKKM Remark 2 says that refining large-prime sieving looks hopeless. The present argument works differently: it reassigns primes that DE's construction discards (q ∈ RQ in (4k/9, 4k/5]) to cover pairs {r, r+q} of singly-covered j, and so saves two large primes per q. DEKKM Remark 5 (C ∩ 13C = ∅ ‘does not exclude other refinements’) leaves room for this. Audit label for Theorem 1 (c ≥ 0.88252 at ℓ = 12): PROVEN (this referee's audit; no gap found).
>
> (`referee/0222-proof1.json`)

## Licence

See [`LICENSE`](LICENSE): CC BY 4.0 for text and data, MIT for code.
