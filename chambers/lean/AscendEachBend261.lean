import AscendEachResponse261
import AscendEachCurve261

open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Ascend.Duets.OneEach
open FourCycles Confinement One.Stable Motion
open Bautin (model)
open Bautin.Sky (Pure Flight)
variable {p : Params} {x : U} {a : Base → Plane} {m : Plane} {s r : ℝ}

namespace Curve
variable {v d : Base} {σ l u ε : ℝ}
def liftZ (p : Params) (a : Base → Plane) := -(gapD p a)
def select (x : U) (p : Params) (a : Base → Plane) (σ : ℝ) :=
  {v∈slice x p | ∃ s,Cross (fit p v) (a v) s ∧ 0≤σ*bend (liftZ p a) (s,v)}

theorem sign (h : Alert x p) (k : Mark p a) :
    ∃σ : ℝ,(σ=1 ∨ σ= -1) ∧ base p∈closure (select x p a σ) := by
  have he : base p∈closure (select x p a 1 ∪ select x p a (-1)) := by
    apply mem_closure_iff_nhds.mpr
    intro V hV
    obtain ⟨v,⟨hv,hw⟩,hs⟩ := mem_closure_iff_nhds.mp h.close _ (inter_mem hV k.frame)
    obtain ⟨u,hu,s,hh,_⟩ := hs.1.descends
    have hz := hw.unique _ hh.pos hh.zero
    subst u
    rcases le_total 0 (bend (liftZ p a) (s,v)) with h|h
    · exact ⟨v,hv,.inl ⟨hs,s,hh,by simpa using h⟩⟩
    exact ⟨v,hv,.inr ⟨hs,s,hh,by simpa using h⟩⟩
  rw [closure_union] at he
  exact he.elim (fun h=>⟨1,.inl rfl,h⟩) (fun h=>⟨-1,.inr rfl,h⟩)

theorem brace (h : Conv (liftZ p a) v l u) (hw : Strong (fit p v)) (hh : Duets.Span (fit p v) (a v) l u)
    (hx : r∈Ioo l u) (hy : s∈Ioo l u) (hs : Cross (fit p v) (a v) r) (hm : u-l<ε)
    (hσ : σ=1 ∨ σ= -1) (hv : 0≤σ*bend (liftZ p a) (r,v)) (he : 0<σ*liftZ p a (s,v)) :
    σ*liftZ p a (s,v)≤ε*R (liftZ p a) (s,v) := by
  let G := liftZ p a
  have hz : D (fit p v) (a v) r=0 := sub_eq_zero.mpr hs.fix
  have h₀ : liftZ p a (r,v)=0 := neg_eq_zero.mpr hz
  rcases hσ with rfl|rfl
  · rw [one_mul] at he hv ⊢
    have ht : r<s := by
      by_contra! hle
      rcases hle.eq_or_lt with rfl|hle
      · exact he.ne' h₀
      exact (hw.sign hs.zero hs.pos hle (fun y hy'=>hh y ⟨hy.1.le.trans hy'.1,hy'.2.trans hx.2.le⟩)
        (neg_pos.mp he).le).ne hz
    simpa only [h₀,sub_zero] using (h.bound hx hy ht hm (h₀.trans_lt he)).1 hv
  rw [neg_one_mul,neg_pos] at he
  rw [neg_one_mul,neg_nonneg] at hv
  rw [neg_one_mul]
  have ht : s<r := by
    by_contra! hle
    rcases hle.eq_or_lt with rfl|hle
    · exact he.ne h₀
    exact (hw.sign hs.zero hs.pos hle (fun y hy'=>hh y ⟨hx.1.le.trans hy'.1,hy'.2.trans hy.2.le⟩) hz.le).not_ge
      (neg_neg_iff_pos.mp he).le
  simpa only [h₀,zero_sub] using (h.bound hy hx ht hm (he.trans_eq h₀.symm)).2 hv

def test (G : Point→ℝ) (σ ε : ℝ) (u : Point) := σ*G u-ε*R G u
theorem testing {G : Point→ℝ} (hg : AnalyticAt ℝ G (r,base p)) (hd : σ*col G (0,d) (r,base p)<0) :
    ∃ε>0,∀ᶠz in 𝓝 ((d,(base p,(0:ℝ))),r),0<z.1.2.2 →
      test G σ ε (guidePoint z)<test G σ ε (z.2,z.1.2.1) ∧
      test G σ 0 (guidePoint z)<test G σ 0 (z.2,z.1.2.1) := by
  let e (b:ℝ) := σ*col G (0,d) (r,base p)-b*col (R G) (0,d) (r,base p)
  have hc : Continuous e := by unfold e;fun_prop
  have he : e 0<0 := by simpa [e] using hd
  obtain ⟨ε,hε,hh⟩ := ((show ∀ᶠ t in 𝓝[>] (0:ℝ),0<t from eventually_mem_nhdsWithin).and
    ((hc.continuousAt.eventually_lt_const he).filter_mono nhdsWithin_le_nhds)).exists
  have hv(b:ℝ)(hf:e b<0):∀ᶠz in 𝓝 ((d,(base p,(0:ℝ))),r),0<z.1.2.2 →
      test G σ b (guidePoint z)<test G σ b (z.2,z.1.2.1) := by
    have h' := R_reg hg
    have h : AnalyticAt ℝ (test G σ b) (r,base p) := (analyticAt_const.mul hg).sub (analyticAt_const.mul h')
    apply response h
    unfold test
    rw [col,((hg.differentiableAt.hasFDerivAt.const_mul σ).fun_sub (h'.differentiableAt.hasFDerivAt.const_mul b)).fderiv]
    exact hf
  exact ⟨ε,hε,((hv ε hh).and (hv 0 he)).mono fun _ h ht=>⟨h.1 ht,h.2 ht⟩⟩
end Curve

end Chambers.Ascend.Duets.OneEach
