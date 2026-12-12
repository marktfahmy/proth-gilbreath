import Gilbreath.Trace

namespace Gilbreath.SourceConfiguration
open Gilbreath.Trace

/-- Source configuration fields omitted from the mathematical trace remain
explicit here. This proof targets the production sparse sweep, not --dense-p2,
benchmark/test modes, or callers that supply arbitrary allocation capacities. -/
structure SourceConfig where
  trace : Config
  densePhase2 : Bool
  segmentBucketCapacity : Nat
  segmentGapCapacity : Nat
  spotEvery : Nat
  deriving DecidableEq, Repr

def sparseSweep (c : Config) (spotEvery : Nat) : SourceConfig :=
  ⟨c,false,524288,160000,spotEvery⟩

def productionSourceConfig : SourceConfig := sparseSweep productionConfig 100

def Supported (s : SourceConfig) : Prop :=
  ConfigValid s.trace ∧ s.densePhase2=false ∧
  s.segmentBucketCapacity=524288 ∧ s.segmentGapCapacity=160000

instance (s : SourceConfig) : Decidable (Supported s) := by
  unfold Supported
  infer_instance

theorem sparseSweep_supported (c : Config) (every : Nat) (hc : ConfigValid c) :
    Supported (sparseSweep c every) := ⟨hc,rfl,rfl,rfl⟩

theorem production_supported : Supported productionSourceConfig := by decide

theorem initial_capacity_words :
    (524288 : Nat)%4=0 ∧ (160000 : Nat)%4=0 ∧
    (524288 : Nat)<2^32 ∧ (160000 : Nat)<2^32 := by decide

/-- The source's largest density estimate for pcut>=98304 is below the fixed
CLI default. The decimal bound is rational; the rounded implementation remains
strictly separated from524288 even by a full unit of rounding error. -/
theorem segment_estimate_margin :
    (1966080 : Nat)*17*135+32769*10000<524288*10000 := by decide

end Gilbreath.SourceConfiguration
