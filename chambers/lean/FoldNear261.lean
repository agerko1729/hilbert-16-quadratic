import FoldPlace261

/-! Joining to the passage without visiting the degenerate
parameter. -/
open Filter Set
open scoped Topology
noncomputable section
namespace Chambers.Twin.Pair
open Chambers.Affine Wheel
open Chart.Pair (Free Data)
variable {a : Chambers.Twin.Pair} {M : Matrix2} {e : ℝ} (h : a.Frame M)
include h

theorem Frame.approach (hg : a.Good) (hm : a.μ ≠ 0) (hs : |a.β| < e)
    (hn : a.Without e) (hf : Free (a.form e)) (he : a.dest M a.fold 6 ≠ 0) :
    ∃ t N u b, JoinedIn U (a.form e) (a.form t) ∧ Pushes N u (a.form t) (Data.F b) ∧
      b.Good ∧ b.Passage ∧ Free b.F := by
  obtain ⟨i,hi,ho⟩ : ∃ i : ℝ, i^2 = 1 ∧ 0 < M.1.1*i := by
    rcases lt_or_gt_of_ne (h.normal hg hm).2.1 with hx|hx
    · exact ⟨-1,by norm_num,by linarith only [hx]⟩
    exact ⟨1,by norm_num,by linarith only [hx]⟩
  obtain ⟨hA,hB,hp⟩ := h.landing hi ho hg hn hs he
  let b := a.data M i
  have hu : Data.Vary b a.fold := by
    refine Data.pack_cont h.continuous_dest.continuousAt ?_ ?_ (h.k _ _) hA hB
    · unfold lft frameOffset lam;fun_prop
    unfold rgt frameOffset lam;fun_prop
  have hc : ContinuousAt (fun t => a.dest M t 6) a.fold :=
    (continuous_apply 6).continuousAt.comp h.continuous_dest.continuousAt
  have he' := a.less_fold hg hn
  have hj : ∀ᶠ t in 𝓝 a.fold,
      a.dest M t 6 ≠ 0 ∧ 0 < (b t).A ∧ 0 < (b t).B ∧ (b t).Passage :=
    (hc.eventually_ne he).and ((continuousAt_const.eventually_lt hu.A hA).and
      ((continuousAt_const.eventually_lt hu.B hB).and (hu.passage hp)))
  obtain ⟨t,⟨ht,ht'⟩,h₁,h₂,h₃,h₄⟩ :=
    ((show ∀ᶠ t in 𝓝[<] a.fold, t ∈ Ioo e a.fold from Ioo_mem_nhdsLT he').and
      (hj.filter_mono nhdsWithin_le_nhds)).exists
  have hm' (s : ℝ) (hs' : s ∈ Icc e t) : Free (a.form s) :=
    h.gain hg hm hs'.1 hs hn (a.up_to hg hn ⟨hs'.1,hs'.2.trans_lt ht'⟩) hf
  have hk := Twin.interval a.cont ht.le (fun _ h => (hm' _ h).1)
  obtain ⟨N,u,hN,_,_⟩ := h.normalize_data hi ho h₁
  obtain ⟨h₅,h₆⟩ := h.data_good hi ho h₁ hg (a.up_to hg hn ⟨ht.le,ht'⟩)
    (hm' _ ⟨ht.le,le_rfl⟩) (hs.trans ht) h₂ h₃
  exact ⟨t,N,u,b t,hk,hN,h₅,h₄,h₆⟩

theorem Frame.partial_height (hg : a.Good) (hm : a.μ ≠ 0) (hs : |a.β| < e)
    (hn : a.Without e) (hf : Free (a.form e)) :
    ∃ f N u b, JoinedIn U (a.form e) f ∧ Pushes N u f (Data.F b) ∧ b.Good ∧ b.Passage ∧ Free b.F := by
  let F := fun t => (a.vary t).form e
  have he : F a.ρ = a.form e := rfl
  have hc : Continuous F := by
    apply continuous_pi
    intro i;fin_cases i <;> simp [F,vary,form] <;> fun_prop
  have hd : Continuous (fun t => (e+a.B*t)^2+4*a.cross*a.v*(1-t^2)) := by fun_prop
  have hw : ∀ᶠ t in 𝓝 a.ρ, (a.vary t).Good ∧ (a.vary t).Without e := by
    have hz : (e+a.B*a.ρ)^2+4*a.cross*a.v*(1-a.ρ^2) < 0 := by
      unfold Without A at hn;linarith only [hn]
    have hp : Continuous (fun t : ℝ => t^2) := by fun_prop
    filter_upwards [hp.continuousAt.eventually_lt continuousAt_const hg.2.2,
      hd.continuousAt.eventually_lt continuousAt_const hz] with t ht ht'
    refine ⟨⟨hg.1,hg.2.1,ht⟩,?_⟩
    change (e+a.B*t)^2+4*a.cross*(a.v*(1-t^2)) < 0
    linarith only [ht']
  have hj := Chart.Pair.nearby hc (b:=a.ρ) (he.symm ▸ hf.1)
  rw [he] at hj
  obtain ⟨r,hr,hj,hG,hW⟩ := ((a.generic h hg (a.negative_cross hg hn) hm).and_eventually (hj.and hw)).exists
  let b := a.vary r
  have hb := h.at_vary r
  have ht : b.dest M b.fold 6 ≠ 0 := by
    rw [hb.parameter]
    exact mul_ne_zero (mul_ne_zero (h.normal hg hm).2.1 (h.normal hg hm).2.2) (sub_ne_zero.mpr hr)
  obtain ⟨t,N,u,b',hk,hM,hP,hQ,hF⟩ := hb.approach hG hm hs hW (hf.join hj) ht
  exact ⟨_,N,u,b',hj.trans hk,hM,hP,hQ,hF⟩

end Chambers.Twin.Pair
