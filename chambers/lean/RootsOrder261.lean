import RootsFrame261
import TiltThird261

/-! Ordering of the three positive-index roots when all are sources. -/
open Set
noncomputable section
namespace Chambers.FourRoots
open Chambers.Affine Chart Duet.Hyper
variable {f : Coeff} {p q r : Plane}

theorem spread (h : Form f) (ha : f 6 ≠ 0) (hp : p ∈ marks f) (hq : q ∈ marks f)
    (hr : r ∈ marks f) (hu : p.1 < q.1) (hv : q.1 < r.1) : p.1 < 0 ∧ 0 < r.1 := by
  let d := data f p r
  have ht := hu.trans hv
  have hh := Tilt.Secant.make h ha hp hr (fun he => ht.ne' (congrArg Prod.fst he))
  obtain ⟨hd,hdp,hdr⟩ := frame hh h ha
  change d.Setup at hd
  have he : Tilt.move d.make (f 4) = f := unshift hh h ha
  have hn : zeros f = zeros d.make := by rw [←he,Tilt.fixed]
  have hz (z : Plane) : det f z = det d.make z := by rw [←he,Tilt.index]
  have hp' := hd.first.mpr (show 0 < det d.make d.p by rw [←hz,hdp]; exact hp.2)
  have hr' := hd.second.mpr (show 0 < det d.make d.q by rw [←hz,hdr]; exact hr.2)
  obtain ⟨_,_,hq',he'⟩ := hd.other (hn.subset hq.1)
    (fun e => hu.ne' (congrArg Prod.fst (e.trans hdp))) (fun e => hv.ne (congrArg Prod.fst (e.trans hdr)))
  let s := -d.r-q.1
  have hQ (t : ℝ) : d.Q t = (t-q.1)*(t-s) := by
    unfold Data.Q at hq' ⊢
    unfold s; linarith only [hq']
  change 0 < p.1*(p.1-r.1)*d.Q p.1 at hp'
  change 0 < r.1*(r.1-p.1)*d.Q r.1 at hr'
  change q.1*det d.make q=d.k*(q.1-p.1)*(q.1-r.1)*(2*q.1+d.r) at he'
  rw [hQ] at hp' hr'
  rw [←hz,show 2*q.1+d.r=q.1-s by unfold s;ring] at he'
  have hb := mul_neg_of_pos_of_neg (mul_pos hd.hk (sub_pos.mpr hu)) (sub_neg.mpr hv)
  constructor
  · by_contra! h₀
    have h₁ := neg_of_mul_pos_right hp' (mul_nonpos_of_nonneg_of_nonpos h₀ (sub_nonpos.mpr ht.le))
    have h₂ := pos_of_mul_neg_right h₁ (sub_nonpos.mpr hu.le)
    have h₃ := mul_neg_of_neg_of_pos hb (sub_pos.mpr ((sub_pos.mp h₂).trans hu))
    exact (mul_pos (h₀.trans_lt hu) hq.2).not_gt (he'.trans_lt h₃)
  by_contra! h₀
  have h₁ := neg_of_mul_pos_right hr' (mul_nonpos_of_nonpos_of_nonneg h₀ (sub_nonneg.mpr ht.le))
  have h₂ := neg_of_mul_neg_right h₁ (sub_nonneg.mpr hv.le)
  have h₃ := mul_pos_of_neg_of_neg hb (sub_neg.mpr (hv.trans (sub_neg.mp h₂)))
  exact (mul_neg_of_neg_of_pos (hv.trans_le h₀) hq.2).not_gt (h₃.trans_eq he'.symm)

theorem middle (h : Form f) (ha : f 6 ≠ 0) (hk : 1 < f 3) (hp : p ∈ Zeros.sources f)
    (hq : q ∈ Zeros.sources f) (hr : r ∈ marks f)
    (hu : p.1 < q.1) (hv : q.1 < r.1) : q.1 < 0 ∧ 0 < r.1 := by
  obtain ⟨hp',hr'⟩ := spread h ha ⟨hp.1,hp.2.1⟩ ⟨hq.1,hq.2.1⟩ hr hu hv
  refine ⟨?_,hr'⟩
  by_contra! h₀
  have hx := (h.1.point hq.1 ha).1
  have hy := h₀.lt_of_ne' hx
  have ht := Tilt.Secant.make h ha hr ⟨hq.1,hq.2.1⟩ (fun he => hv.ne (congrArg Prod.fst he))
  let t := Tilt.short f r q
  let g := Tilt.move f t
  obtain ⟨hm,hz⟩ := ht.matched hv
  have hfg := Tilt.form h t
  have he : Tilt.move f t 3 = f 3 := by rw [Tilt.spec h.1]; rfl
  have h₁ := Tilt.third hfg.1 hm.1.1 hm.2.1 ((Tilt.fixed f t).symm.subset hp.1)
    ht.ny hz (hu.trans hv).ne hu.ne
  have h₂ : 0 < p.1*tr g p := by
    rw [h₁,he]
    exact add_pos (sub_pos.mpr ((mul_neg_of_pos_of_neg (mul_pos (zero_lt_one.trans hk) (add_pos hr' hy)) hp').trans
      (mul_pos (by linarith) (sq_pos_of_ne_zero hp'.ne))))
      (mul_pos (mul_pos (sub_pos.mpr hk) hr') hy)
  have h₃ := neg_of_mul_pos_right h₂ hp'.le
  have h₄ := hm.2.2.2
  rw [Tilt.rate h.1] at h₃ h₄
  have h₅ := mul_pos_of_neg_of_neg hp' (show t*p.2 < 0 by linarith only [h₃,hp.2.2])
  have h₆ := mul_neg_of_pos_of_neg hy (show t*q.2 < 0 by linarith only [h₄,hq.2.2])
  rw [mul_left_comm,h.1.xy hp.1] at h₅
  rw [mul_left_comm,h.1.xy hq.1] at h₆
  exact h₆.not_gt h₅

theorem ordered (h : Form f) (ha : f 6 ≠ 0) (hc : (Zeros.sources f).ncard = 3) :
    ∃ p ∈ Zeros.sources f, ∃ q ∈ Zeros.sources f, ∃ r ∈ Zeros.sources f, p.1 < q.1 ∧ q.1 < r.1 := by
  obtain ⟨p,q,r,h₁,h₂,h₃,he⟩ := ncard_eq_three.mp hc
  have hp : p ∈ Zeros.sources f := by simp [he]
  have hq : q ∈ Zeros.sources f := by simp [he]
  have hr : r ∈ Zeros.sources f := by simp [he]
  have hn {p q : Plane} (hp : p ∈ Zeros.sources f) (hq : q ∈ Zeros.sources f) (hn : p ≠ q) : p.1 ≠ q.1 :=
    (Tilt.Secant.make h ha ⟨hq.1,hq.2.1⟩ ⟨hp.1,hp.2.1⟩ hn).nx
  rcases lt_or_gt_of_ne (hn hp hq h₁) with u|u
  · rcases lt_or_gt_of_ne (hn hq hr h₃) with v|v
    · exact ⟨p,hp,q,hq,r,hr,u,v⟩
    rcases lt_or_gt_of_ne (hn hp hr h₂) with w|w
    · exact ⟨p,hp,r,hr,q,hq,w,v⟩
    exact ⟨r,hr,p,hp,q,hq,w,u⟩
  rcases lt_or_gt_of_ne (hn hp hr h₂) with v|v
  · exact ⟨q,hq,p,hp,r,hr,u,v⟩
  rcases lt_or_gt_of_ne (hn hq hr h₃) with w|w
  · exact ⟨q,hq,r,hr,p,hp,w,v⟩
  exact ⟨r,hr,q,hq,p,hp,w,u⟩

end Chambers.FourRoots
