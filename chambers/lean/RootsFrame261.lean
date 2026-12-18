import RootsThree261

/-! Reconstructing the four-parameter root chart from three
positive-index marks on the transverse hyperbola. -/
open Set
noncomputable section
namespace Chambers.FourRoots
open Chambers.Affine Chart Duet.Hyper Data
variable {f : Coeff} {p q r : Plane}

theorem frame (h : Tilt.Secant f p q) (hf : Form f) (ha : f 6 ≠ 0) :
    Setup (data f p q) ∧ (data f p q).p = p ∧ (data f p q).q = q := by
  obtain ⟨hx,hp⟩ := hf.1.point h.first.1 ha
  obtain ⟨hy,hq⟩ := hf.1.point h.second.1 ha
  have hn := h.nx
  have hk : 0 < f 3 := hf.2.elim (fun h => h.1) (fun h => zero_lt_one.trans h.1)
  exact ⟨⟨hk,hx,hy,hn,ha⟩,hp.symm,hq.symm⟩

theorem unshift (h : Tilt.Secant f p q) (hf : Form f) (ha : f 6 ≠ 0) :
    Tilt.move (data f p q).make (f 4) = f := by
  let w := data f p q
  obtain ⟨hw,hp,hq⟩ := frame h hf ha
  change Setup w at hw
  have h₁ : w.d = f 1 := by unfold d w data; field_simp [show f 3 ≠ 0 from hw.hk.ne']; ring
  have h₂ : w.c = f 5 := by
    unfold c w data
    field_simp [ha,show f 3 ≠ 0 from hw.hk.ne',show p.1 ≠ 0 from hw.hx,show q.1 ≠ 0 from hw.hy]
  have he (z : Plane) (he : vel w.make z = 0) (hv : vel f z = 0) :
      w.j+f 4*f 6-f 0+(w.e-f 2)*z.2 = 0 := by
    have hz := hf.1.xy hv
    rw [make,rect_vel,h₁,h₂,show w.k=f 3 from rfl] at he
    have hL := congrArg Prod.fst he
    have hR := congrArg Prod.fst hv
    simp only [vel,hom,Prod.fst_zero] at hL hR
    linear_combination hL-hR+f 4*hz
  have hs := he _ hw.roots.1 (by rw [hp]; exact h.first.1)
  have ht := he _ hw.roots.2 (by rw [hq]; exact h.second.1)
  have h₃ : w.e = f 2 := by
    apply sub_eq_zero.mp
    apply (mul_eq_zero.mp (show (w.e-f 2)*(w.q.2-w.p.2) = 0 by linarith only [hs,ht])).resolve_right
    exact sub_ne_zero.mpr hw.ny
  rw [h₃,sub_self,zero_mul,add_zero] at hs
  have h₄ := sub_eq_zero.mp hs
  change Tilt.move w.make (f 4) = f
  rw [Tilt.spec w.rectangular]
  obtain ⟨a,b,c,d,e⟩ := hf.1
  funext i
  fin_cases i <;> simp [make,rect,show w.k=f 3 from rfl,show w.a=f 6 from rfl,h₁,h₂,h₃,h₄,a,b,c,d,e]


theorem extract (hf : Form f) (ha : f 6 ≠ 0) (hk : 1 < f 3)
    (hp : p ∈ marks f) (hq : q ∈ marks f) (hr : r ∈ marks f)
    (hx : p.1 < q.1) (hy : q.1 < 0) (hv : 0 < r.1) :
    ∃ w : Row, w.Shape ∧ w.a=f 6 ∧ w.p=p ∧ w.q=q ∧ w.r=r ∧ w.form (f 4) = f := by
  have hh := Tilt.Secant.make hf ha hp hq (fun he => hx.ne' (congrArg Prod.fst he))
  let d := data f p q
  obtain ⟨hd,hdp,hdq⟩ := frame hh hf ha
  change Setup d at hd
  have he : Tilt.move d.make (f 4) = f := unshift hh hf ha
  have hn : zeros f = zeros d.make := by rw [←he,Tilt.fixed]
  have hz (z : Plane) : det f z = det d.make z := by rw [←he,Tilt.index]
  have hp' := hd.first.mpr (show 0 < det d.make d.p by rw [←hz,hdp]; exact hp.2)
  have hq' := hd.second.mpr (show 0 < det d.make d.q by rw [←hz,hdq]; exact hq.2)
  have hr' := (hd.other (hn.subset hr.1)
    (fun e => (hx.trans (hy.trans hv)).ne' (congrArg Prod.fst (e.trans hdp)))
    (fun e => (hy.trans hv).ne' (congrArg Prod.fst (e.trans hdq)))).2.2.1
  let u := -d.r-r.1
  have hs : u*r.1 = d.s := by unfold Q at hr'; unfold u; linarith only [hr']
  let w : Row := ⟨f 3,f 6,p.1,u,q.1,r.1⟩
  have he' : w.data = d := by
    have ht : -(u+r.1)=d.r := by unfold u; ring
    unfold Row.data w
    dsimp only
    rw [ht,hs]
    rfl
  have h₁ := pos_of_mul_pos_right hp' (mul_pos_of_neg_of_neg (hx.trans hy) (sub_neg.mpr hx)).le
  have h₂ := neg_of_mul_pos_right hq' (mul_neg_of_neg_of_pos hy (sub_pos.mpr hx)).le
  change 0 < d.Q p.1 at h₁
  change d.Q q.1 < 0 at h₂
  rw [←he',w.factor] at h₁ h₂
  have h₃ := neg_of_mul_pos_left h₁ (sub_nonpos.mpr (hx.trans (hy.trans hv)).le)
  have h₄ := pos_of_mul_neg_left h₂ (sub_nonpos.mpr (hy.trans hv).le)
  refine ⟨w,⟨hk,ha,sub_neg.mp h₃,sub_pos.mp h₄,hy,hv⟩,rfl,hdp,hdq,(hf.1.point hr.1 ha).2.symm,?_⟩
  rw [Row.form,Row.base,he',he]

end Chambers.FourRoots