import LineContact261

open Set Function
noncomputable section
namespace Chambers.Line
open FourCycles (DoubleParams)
open FourCycles.DoubleParams (Graph)
variable {p : DoubleParams} {m a b x y t : ℝ} {g : Graph p m}

abbrev Flight (g : Graph p m) (a b : ℝ) := g.Track (-1) 1 a b

structure Wings (g : Graph p m) where
  L : Flight g g.l 1
  R : Flight g 1 g.h
  left : L.u L.h = g.l
  right : R.u R.h = g.h

theorem Shape.wings (h : Shape p) (g : Graph p m) : Nonempty (Wings g) := by
  obtain ⟨v,hv⟩ := h.ltracks g
  obtain ⟨w,hw⟩ := h.rtracks g
  exact ⟨⟨v,w,hv,hw⟩⟩

theorem Wings.decr (w : Wings g) (h : Shape p) : StrictAntiOn w.L.u (Icc 0 w.L.h) := by
  apply strictAntiOn_of_deriv_neg (convex_Icc _ _) w.L.uc
  rw [interior_Icc]
  intro t ht
  rw [(w.L.ud t ht).deriv,neg_neg]
  exact one_div_neg.mpr ((h.neg (g.lp.trans (w.L.interior ht).1)).mpr (w.L.in_pair ht).2)

theorem Wings.incr (w : Wings g) (h : Shape p) : StrictMonoOn w.R.u (Icc 0 w.R.h) := by
  apply strictMonoOn_of_deriv_pos (convex_Icc _ _) w.R.uc
  rw [interior_Icc]
  intro t ht
  rw [(w.R.ud t ht).deriv,neg_neg]
  exact one_div_pos.mpr ((h.sign (g.lp.trans (w.R.interior ht).1)).mpr (w.R.in_pair ht).1)

theorem Wings.contact (w : Wings g) (ht : t ∈ Ioo 0 (min w.L.h w.R.h))
    (eq : w.L.Q t = w.R.Q t) : Contact p (w.L.u t) (w.R.u t) := by
  have hL := w.L.in_pair ⟨ht.1,ht.2.trans_le (min_le_left _ _)⟩
  have hR := w.R.in_pair ⟨ht.1,ht.2.trans_le (min_le_right _ _)⟩
  exact ⟨g.lp.trans hL.1,hL.2,hR.1,w.L.match_F w.R (by norm_num) (Ioo_subset_Icc_self ht),
    by simpa [Graph.Track.Q] using eq⟩

theorem Wings.touches (w : Wings g) (h : Shape p) : ∃ l r, Contact p l r := by
  obtain ⟨s,hs,hs'⟩ := w.L.not_ordered w.R (by norm_num) (by rw [w.right,g.Wh])
  obtain ⟨t,ht,ht'⟩ := w.R.not_ordered w.L (by norm_num) (by rw [w.left,g.Wl])
  rw [min_comm] at ht
  obtain ⟨u,hu,he⟩ := isPreconnected_Ioo.intermediate_value₂ hs ht
    (fun _ hv => (h.dQ w.L ⟨hv.1,hv.2.trans_le (min_le_left _ _)⟩).continuousAt.continuousWithinAt)
    (fun _ hv => (h.dQ w.R ⟨hv.1,hv.2.trans_le (min_le_right _ _)⟩).continuousAt.continuousWithinAt)
    hs' ht'
  exact ⟨_,_,w.contact hu he⟩

def Bound (v : Flight g a b) (w : Flight g x y) :=
    (∀ t ∈ Ioo 0 (min v.h w.h), v.Q t = w.Q t → ∀ s ∈ Ioo t v.h, slope p (v.u s) < 1/4) ∨
      ((∀ t ∈ Ioo 0 v.h, 0 < v.Q t) ∧ AntitoneOn (fun t => v.Q t/t) (Ioo 0 v.h))

theorem duration (h : Shape p) (v : Flight g a b) (w : Flight g x y)
    (hu : g.u.v (v.u v.h) = 0) (hd : g.d.v (v.u v.h) = 0)
    (hc : ∀ t ∈ Ioo 0 (min v.h w.h), v.Q t = w.Q t → slope p (v.u t) < slope p (w.u t))
    (hb : Bound v w) : g.τ (v.u v.h) < g.τ (w.u w.h) := by
  obtain ⟨A⟩ := v.realize (by norm_num)
  obtain ⟨B⟩ := w.realize (by norm_num)
  have he := w.not_ordered v (by norm_num) (by simp [Graph.W,hu,hd])
  rw [min_comm] at he
  have eq₀ : A.f.n.speed 0 = B.f.n.speed 0 ∧ A.f.p.speed 0 = B.f.p.speed 0 :=
    ⟨A.n₀.trans B.n₀.symm,A.p₀.trans B.p₀.symm⟩
  have hf : ∀ t ∈ Ioo 0 A.f.h, DifferentiableAt ℝ v.Q t := by
    rw [A.h]; exact fun _ ht => (h.dQ _ ht).differentiableAt
  have hg : ∀ t ∈ Ioo 0 B.f.h, DifferentiableAt ℝ w.Q t := by
    rw [B.h]; exact fun _ ht => (h.dQ _ ht).differentiableAt
  have step (t) (ht : t ∈ Ioo 0 (min v.h w.h)) (hh : v.Q t = w.Q t) : deriv v.Q t < deriv w.Q t := by
    rw [(h.dQ v ⟨ht.1,ht.2.trans_le (min_le_left _ _)⟩).deriv,
      (h.dQ w ⟨ht.1,ht.2.trans_le (min_le_right _ _)⟩).deriv]
    exact hc t ht hh
  have dur : B.f.duration < A.f.duration := by
    rcases hb with hb | ⟨hpos,hr⟩
    · apply A.f.longer_after B.f eq₀ (A.rest hu hd) B.loss (by rwa [A.h,B.h]) hf hg
      rw [A.h,B.h]
      exact fun t ht hh => ⟨step t ht hh, fun s hs =>
        (h.dQ v ⟨ht.1.trans hs.1,hs.2⟩).deriv.symm ▸ hb t ht hh s hs⟩
    apply A.f.longer_ratio B.f eq₀ (A.rest hu hd) B.loss (by rwa [A.h,B.h]) hf hg
    · rw [A.h,B.h]; exact step
    · rwa [A.h]
    · rwa [A.h]
  rw [A.eq,B.eq] at dur
  linarith only [dur]

end Chambers.Line
