import AscendBasinSafe261
import ExteriorGerm261

/-! At an order-two endpoint with at most one exterior marked
cycle, sufficiently close saturated fields share one chamber. -/
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Ascend.Basin
open Chambers.Affine
open Bautin (model)
variable {f : Coeff} {p : Plane}
def sunlit : Set (Coeff × Plane) := {w | Hopf.Steps (-1) 0 w ∧ w.1∈U ∧ 3≤(sizes w.1 w.2).2}

theorem sunlit_of_stack {a : FourCycles.Params} (s : Stack a p) (hu : model a∈U) (ht : a.field.trace p<0) :
    (model a,p)∈sunlit := by
  have hh : tr (model a) p<0 := (trace _ _).symm.trans_lt ht
  refine ⟨⟨(evalu _ _).symm.trans s.low.zero,mul_pos_of_neg_of_neg hh (by norm_num)⟩,hu,?_⟩
  simp only [sizes,model_field]
  exact s.count

theorem quintic_end (hs : Hopf.SimpleMark f p) (h₁ : Hopf.first f p=0) (h₂ : Hopf.second f p<0)
    (hbase : ((field f).nest p).encard≤1) (ha : (f,p)∈closure sunlit) :
    ((field f).nest p).Nonempty ∧ ∃ V∈𝓝 (f,p), ∀ u∈sunlit∩V, ∀ v∈sunlit∩V, JoinedIn U u.1 v.1 := by
  obtain ⟨r,hr,h⟩ := Hopf.quintic_bound hs.zero hs.trace hs.positive h₁ h₂.ne
  have he : ∀ᶠ w in 𝓝 (f,p), w∈sunlit →
      ((field f).nest p).Nonempty ∧ w∈Hopf.grown (-1) 2 f p := by
    filter_upwards [h,hs.upper hr,hs.rest] with w hu hv hw hf
    obtain ⟨ha,hb,hm⟩ := hf
    have hh : (field w.1).cycles.encard≤(field f).cycles.encard+2 :=
      hv.1.trans (add_le_add le_rfl (hu ha.1))
    have hg := hw ha.1
    rw [←(cycles_finite f).cast_ncard_eq,←(cycles_finite w.1).cast_ncard_eq] at hh
    change 3≤((field w.1).nest w.2).encard at hm
    rw [←(nest_finite w.1 w.2).cast_ncard_eq] at hm
    rw [←(nest_finite f p).cast_ncard_eq] at hbase
    have hhi : (field w.1).cycles.ncard≤(field f).cycles.ncard+2 := by exact_mod_cast hh
    have hlo : 3≤((field w.1).nest w.2).ncard := by exact_mod_cast hm
    have htop : ((field f).nest p).ncard≤1 := by exact_mod_cast hbase
    refine ⟨?_,ha,hb,?_⟩
    · by_contra! hx
      rw [hx,ncard_empty] at hg
      omega
    apply Prod.ext
    · change (field w.1).cycles.encard=(field f).cycles.encard+2
      rw [←(cycles_finite f).cast_ncard_eq,←(cycles_finite w.1).cast_ncard_eq]
      exact_mod_cast (show (field w.1).cycles.ncard=(field f).cycles.ncard+2 by omega)
    change ((field w.1).nest w.2).encard=((field f).nest p).encard+2
    rw [←(nest_finite f p).cast_ncard_eq,←(nest_finite w.1 w.2).cast_ncard_eq]
    exact_mod_cast (show ((field w.1).nest w.2).ncard=((field f).nest p).ncard+2 by omega)
  let B := {w | w∈sunlit → ((field f).nest p).Nonempty ∧ w∈Hopf.grown (-1) 2 f p}
  obtain ⟨w,hw,hf⟩ := mem_closure_iff_nhds.mp ha B he
  obtain ⟨V,hV,hconn⟩ := (hs.two_germ h₁ (mul_pos_of_neg_of_neg h₂ (by norm_num : (-1:ℝ)<0))).2 univ univ_mem
  refine ⟨(hw hf).1,V∩B,inter_mem hV he,fun u hu v hv => ?_⟩
  have hh := hconn u ⟨(hu.2.2 hu.1).2,hu.2.1⟩ v ⟨(hv.2.2 hv.1).2,hv.2.1⟩
  exact (hh.map continuous_fst.continuousOn).mono (by rintro _ ⟨_,hw,rfl⟩;exact hw.1.2.1)

end Chambers.Ascend.Basin
