import AscendDuetMix261
import AscendShelfShort261

/-! Compact optimization can be carried out with fixed
    homogeneous data and ordinate bounded away from zero. -/
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Ascend.Duets
open FourCycles (Params)
open Shelf (Site Approach)
variable {x y : U} {u v w : Site} {c : ℝ} {p : Params}

def border (v : Site) := reserve (param (tip (param v)))
def allowed (x y : U) (v : Site) (c : ℝ) : Set Site :=
  {w | Mix x y w ∧ w.1=v.1 ∧ v.2.1≤w.2.1 ∧ test (border v) c v≤test (border v) c w}

theorem tip_fixed (h : w.1=v.1) : tip (param w)=tip (param v) := by
  unfold tip ridge crest endA Params.θ Params.k Params.t param Shelf.form
  simp only [h]

theorem Mix.adjust (h : Mix x y v) : ∃w,Mix x y w ∧ reserve (param w)≠border w := by
  by_cases he : reserve (param v)=border v
  swap;exact ⟨v,h,he⟩
  let f := fun z:ℝ=>(v.1,v.2.1,v.2.2.1-z,v.2.2.2)
  have hf : Continuous f := by unfold f;fun_prop
  have h₀ : f 0=v := by simp [f]
  have ht := (hf.tendsto 0).mono_left (show 𝓝[>] (0:ℝ)≤𝓝 0 from nhdsWithin_le_nhds)
  rw [h₀] at ht
  obtain ⟨z,hz,hc⟩ := (eventually_mem_nhdsWithin.and (ht.eventually h.near)).exists
  refine ⟨f z,hc (Shelf.grounded (v:=v) h.1.2.focus),?_⟩
  have hp : 0<weightA (param v) (param v).A := Real.exp_pos _
  have hB : border (f z)=border v := rfl
  rw [hB,←he]
  apply ne_of_gt
  let p := param v
  change (Shelf.red p p.A p.e-p.θ)*weightA p p.A<(Shelf.red p p.A (p.e-z)-p.θ)*weightA p p.A
  apply mul_lt_mul_of_pos_right _ hp
  unfold Shelf.red
  exact sub_lt_sub_right (sub_lt_sub_left (sub_lt_self _ hz) _) _

theorem small_test (he : reserve (param v)≠border v) :
    ∃c>0,c*endA (param v)<test (border v) c v := by
  have hp := sq_pos_of_ne_zero (sub_ne_zero.mpr he)
  have hd : (0:ℝ)*endA (param v)<test (border v) 0 v := by simp only [test,zero_mul,add_zero];exact hp
  have hf : Continuous (fun c:ℝ=> c*endA (param v)) := by fun_prop
  have hg : Continuous (fun c:ℝ=>test (border v) c v) := by unfold test;fun_prop
  exact (eventually_mem_nhdsWithin.and ((hf.continuousAt.eventually_lt hg.continuousAt hd).filter_mono
    (show 𝓝[>] (0:ℝ)≤𝓝 0 from nhdsWithin_le_nhds))).exists

theorem Ready.size (h : Ready p) : p.β≤4*(-p.θ) := by
  obtain ⟨b,w⟩ := h.bed
  have hS : b.S<4 := by
    have he := (bounds w.region).1
    linarith only [S_bound w h.focus,mul_lt_mul_of_pos_right he b.S_pos]
  have hb : p.β=b.u*(b.S-1) := by
    unfold Params.β
    rw [(Fence.Two.levels w.cold.repr).2,root_radius h.focus w.cold.repr]
    have := w.region.pos
    unfold FourCycles.Positive.Profile.s
    field_simp;ring
  rw [hb]
  have he := w.cold.repr.u_eq
  linarith only [he,b.u_pos,mul_lt_mul_of_pos_left hS b.u_pos]

theorem Mix.bound (h : Mix x y v) : v.2.1≤5 := by
  have hp := h.2.2.range
  have hs := (h.2.1.frame hp).size
  have hq : 0<v.1.1 := hp.left
  have ha : 0<v.2.1 := hp.pos
  change (1+2*v.1.1)*(1+v.2.1)≤5 at hs
  linarith only [hs,hq,mul_pos hq ha]

theorem enclosed : IsCompact (closure (allowed x y v c)) := by
  let p := param v
  let K := Icc v.2.1 5 ×ˢ Icc 0 (4*(-p.θ))
  let f : Plane → Site := fun z=>(v.1,z.1,(p.C+(1+p.q)*p.t^2)*(1-z.1)-z.2,0)
  have hf : Continuous f := by unfold f;fun_prop
  have hc : IsCompact (f '' K) := (isCompact_Icc.prod isCompact_Icc).image hf
  apply hc.of_isClosed_subset isClosed_closure
  apply closure_minimal _ hc.isClosed
  rintro w ⟨h,hw,ha,_⟩
  have hθ : (param w).θ=p.θ := by unfold p Params.θ Params.k param Shelf.form;simp only [hw]
  have hz := Shelf.grounded h.1.2.focus
  refine ⟨(w.2.1,(param w).β),⟨⟨ha,h.bound⟩,h.1.2.focus.amplitude.le,hθ ▸ h.1.2.size⟩,?_⟩
  rw [←Shelf.red_eq h.1.2.focus]
  unfold f p Shelf.red Params.t param Shelf.form
  simp only [←hw,sub_sub_cancel,←hz]

end Chambers.Ascend.Duets