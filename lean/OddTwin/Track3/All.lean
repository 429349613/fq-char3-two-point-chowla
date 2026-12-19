module

public import OddTwin.Track3.VerifiedTrack3
public import OddTwin.Track3.KloostermanCRT
public import OddTwin.Track3.D3SharedAbsoluteRows
public import OddTwin.Track3.D3SignedFiniteTelescoping
public import OddTwin.Track3.VerifiedMonicCRTAssembly
public import OddTwin.Track3.WeightedDegenerate
public import OddTwin.Track3.ProjectedRankOne
public import OddTwin.Track3.WeightedRemaining
public import OddTwin.Track3.CompleteCRTReplacement
public import OddTwin.Track3.CRTSpectralTerminal
public import OddTwin.Track3.LiteralCornerCRT
public import OddTwin.Track3.SharedZeroMode
public import OddTwin.Track3.UnitRecenter
public import OddTwin.Track3.MobiusGOSBoundary
public import OddTwin.Track3.DirectCRTVariance
public import OddTwin.Track3.Kl2FrobeniusPurity
public import OddTwin.Track3.Kl2QuadraticFibre
public import OddTwin.Track3.Kl2QuadraticIdentity

/-!
Umbrella module importing all 18 verified, non-duplicate Track 3 Lean 4.36 modules.
Excluded upstream duplicates/subsets: CombinedTrack3 (identical to VerifiedTrack3),
MonicCRTAssembly (identical to VerifiedMonicCRTAssembly), MobiusCorrelation (subset
of VerifiedTrack3), WeilTraceTerminal (subset of VerifiedTrack3).
Excluded drafts/snapshots: PrimeSpecializationDraft, TraceImplicationDraft, WeightBound.upstream.
-/
