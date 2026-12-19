import SkiesCoastTwain261
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Skies.Median.Coast
open Chambers.Affine Trine Chart Wheel
variable {w z:Data} {u t:ℝ} {f:Coeff}

theorem Tame.matches (h:w.Roots) (ht:0<rate w*w.m):Tame w:=by
  rcases mul_pos_iff.mp ht with ⟨hp,hm⟩|⟨hn,hm⟩
  · exact Tame.source h (pos_of_mul_pos_right (hp.trans_eq h.tq.symm) h.hC.le) hm
  exact Tame.sink h (neg_of_mul_neg_right (h.tq.trans_lt hn) h.hC.le) hm.ne

structure Twins (w:Data):Prop where
  h:w.Roots
  hu:test w<0
  ht:0<rate w*w.m
  pair:Spoke.Pair w.f w.q
theorem Twins.of_count (h:w.Roots) (hu:test w<0) (ht:0<rate w*w.m)
    (hn:1<(sizes w.f w.q).2):Twins w:=by
  obtain ⟨I,J,hI,hJ,hn⟩:=one_lt_encard_iff.mp hn
  exact ⟨h,hu,ht,I,J,hI.1.1,hI.2.2,hJ.1.1,hJ.2.2,hn⟩

theorem nest_lower' (hf : ¬neutral f) (p : Plane) :
    ∀ᶠ v : Coeff × Plane in 𝓝 (f,p), vel v.1 v.2 = 0 →
      ((field f).nest p).encard ≤ ((field v.1).nest v.2).encard := by
  have he : (field f).nest p = (field f).hyperbolicNest p :=
    Subset.antisymm (fun _ h => ⟨h,Return.orbit_hyperbolic hf h.1.1⟩) (fun _ h => h.1)
  by_cases hp : occupied f p
  swap
  · have he : (field f).nest p = ∅ := Set.not_nonempty_iff_eq_empty.mp hp
    simp [he]
  obtain ⟨e⟩ := FourCycles.Retention.continuation (occupied_good hp)
  obtain ⟨n,hn⟩ := (nest_finite f p).exists_encard_eq_coe
  have hh := FourCycles.Retention.persists e (he ▸ hn.ge)
  have hlim : Tendsto (fun v : Coeff × Plane => FourCycles.Flow.coefficients (field v.1))
      (𝓝 (f,p)) (𝓝 (FourCycles.Flow.coefficients (field f))) :=
    (physical_params.comp continuous_fst).tendsto _
  filter_upwards [hlim.eventually hh,hlim.eventually e.unique,
    (continuous_snd.tendsto (f,p)).eventually (e.openU.mem_nhds e.memU)] with v hv he hq hh
  have hzero : (field v.1).eval v.2 = 0 := (field_eval _ _).trans hh
  rw [←(he v.2 hq).1 hzero, FourCycles.Flow.field_coefficients] at hv
  rw [hn]
  exact hv.trans (Set.encard_mono (fun _ h => h.1))


namespace Twins
variable (h:Twins w)
include h
theorem trace:tr w.f w.q≠0:=right_ne_zero_of_mul (h.h.tq.trans_ne (left_ne_zero_of_mul h.ht.ne'))
theorem turns:Turns w:=by
  obtain ⟨G,_,hG,hg,_⟩:=h.pair
  have hv:Binest.Circle w.f w.q G:=⟨hG,hg,h.h.zn.2.1⟩
  simpa only [Turns,Node.Focus,trace_jac,determinant_jac] using hv.focus
theorem tame:Tame w:=Tame.matches h.h h.ht
theorem nonneutral:¬neutral w.f:=by
  have he:=h.tame.2
  unfold Sct.Stable at he;rw [Perturb.coefficients_field] at he
  exact (he h.pair.forced).no_neutral (wraps h.h h.turns)
theorem size:sizes w.f w.q=(2,2):=by
  have he:=h.nonneutral
  obtain ⟨I,J,hi,ha,hj,hb,hn⟩:=h.pair
  have hu:(field w.f).cycles=(field w.f).nest w.q:=by
    ext G;exact ⟨fun hG=>⟨hG,(field_eval _ _).trans h.h.zn.2.1,wraps h.h h.turns _ hG.1⟩,fun hG=>hG.1⟩
  have hv:{I,J}⊆(field w.f).cycles:=pair_subset (Return.orbit_isolated he hi) (Return.orbit_isolated he hj)
  have hh:=encard_mono hv
  rw [encard_pair hn,hu] at hh
  have ht:=le_antisymm h.tame.1 hh
  simp only [sizes,hu,ht]
theorem avoids (ht:0<(t-rate w)*rate w) (hT:Turns (atRate w t)):¬circuit (atRate w t).f:=by
  have he:(sizes w.f w.q).2=2:=congrArg Prod.snd h.size
  rcases mul_pos_iff.mp ht with ⟨hp,hs⟩|⟨hp,hs⟩
  · exact (breeze h.h hp).twain (at_roots h.h t) h.hu hT
      ⟨pos_of_mul_pos_right (hs.trans_eq h.h.tq.symm) h.h.hC.le,h.nonneutral,he⟩
  have hn:¬neutral (-w.f):=by
    intro hh
    have hg:=reverse_neutral hh
    rw [neg_one_smul,neg_neg] at hg;exact h.nonneutral hg
  have hv:0<tr (-w.f) w.q:=by rw [Node.neg_tr];exact neg_pos.mpr (neg_of_mul_neg_right (h.h.tq.trans_lt hs) h.h.hC.le)
  rw [sizes_neg] at he
  exact (gale h.h hp).twain (at_roots h.h t) h.hu hT ⟨hv,hn,he⟩
end Twins
end Chambers.Skies.Median.Coast