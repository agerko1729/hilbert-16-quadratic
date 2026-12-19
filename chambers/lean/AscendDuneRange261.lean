import AscendDuneAlone261

open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Ascend.Dune
open Chambers.Affine
open Offset (Raw)
open Duets (Source Low)
open Bautin.Sky (Pure)
variable {p : Raw} {m : Plane} {f : Coeff} {x : Last.Row} {n : ℕ}

open FourCycles (Params)
open Bautin (model)
open Skies.Median (Access)
variable {c : Params} {z : Plane} {b : Bool}
local notation "param" => Shelf.form
local notation "codeP" => Shelf.code
variable {v : Shelf.Site}
open FourCycles Confinement
open FourCycles.One.Stable (Cross)
open Bautin.Sky (Flight Roof)
open Duets (regular_cross)
open FourCycles.Restoration FourCycles.One.Stable
local notation "Δ" => Duets.D
open Fence.Port (Pair)
variable {x y : ℝ}
open Duets (Limits Free Stem)
variable {R : ℝ}

variable {L:ℝ}
theorem fixed_test (hx:HasRay c.field m x) (he:c.field.eval m=0) :
    ContinuousAt (fun f:Coeff=>Confinement.delta (field f) m x) (model c) := by
  let u (g:Coeff) := ((Flow.coefficients (field g),m),x)
  have hu : ContinuousAt u (model c) :=
    (Affine.physical_params.continuousAt.prodMk continuousAt_const).prodMk continuousAt_const
  have hd : ContinuousAt rayDisp (u (model c)) := (hx.family he).1.continuousAt
  simpa only [Function.comp_def,u,rayDisp,Flow.field_coefficients] using hd.comp hu
theorem band_test (h:Duets.Span c m L R) (he:c.field.eval m=0) :
    ∀ᶠ g in 𝓝 (model c),∀x∈Icc L R,HasRay (field g) m x :=by
  apply isCompact_Icc.eventually_forall_of_forall_eventually
  intro x hx
  let u (g:Coeff × ℝ) := ((Flow.coefficients (field g.1),m),g.2)
  have hu: ContinuousAt u (model c,x) :=
    ((Affine.physical_params.comp continuous_fst).continuousAt.prodMk continuousAt_const).prodMk continuousAt_snd
  have hd : ∀ᶠ w in 𝓝 (u (model c,x)),HasRay (Flow.field w.1.1) w.1.2 w.2 := ((h _ hx).family he).2
  simpa only [u,Flow.field_coefficients] using hu.eventually hd

theorem Still.forced (h:Still c m) (hu:Top c) (hr:Duets.Span c m L R)
    (he:L<R) (hl:0<Δ c m L) (hd:Δ c m R<0) : Tests.Forced (model c) m :=by
  filter_upwards [h.alone_near hu,band_test hr h.zero,
    (fixed_test (hr _ ⟨le_rfl,he.le⟩) h.zero).eventually_mem (Ioi_mem_nhds hl),
    (fixed_test (hr _ ⟨he.le,le_rfl⟩) h.zero).eventually_mem (Iio_mem_nhds hd)] with g hu hr hl hd hz
  have he' := (field_eval g m).trans hz
  have hc:ContinuousOn (Confinement.delta (field g) m) (Icc L R):=fun t ht=>
    (((hr _ ht).regular he').1.sub analyticAt_id).continuousAt.continuousWithinAt
  obtain ⟨t,ht,hf⟩:=intermediate_value_Icc' he.le hc ⟨hd.le,hl.le⟩
  obtain ⟨G,_,hv⟩:=(hr _ ht).orbit he' (sub_eq_zero.mp hf)
  exact ⟨G,hv.periodic,hu hz _ hv.periodic⟩

end Chambers.Ascend.Dune
