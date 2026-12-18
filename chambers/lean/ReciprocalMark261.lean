import ReciprocalNo261

/-! Each return on a rectangular field is on the side of its
enclosed mark, when the horizontal node direction is omitted. -/
open Set
noncomputable section
namespace Chambers.Chart.Gain
open Chambers.Affine Wheel
variable {f : Coeff} {p : Plane} {q : Space} {z : ℝ → Space} {t i : ℝ} {N : Network f}

def Y (a : Space) := a.1.2

theorem up (hf : Rect f) (ha : f 6 ≠ 0) (hw : q.2 ≠ 0) (hy : Y q = 0) :
    0 < f 6 * Y (compact f q) := by
  change q.1.2 = 0 at hy
  simp only [Y,compact,hom,hy,hf.1,hf.2.2.1,mul_zero,zero_mul,add_zero,sub_zero,
    zero_pow (by norm_num : 2 ≠ 0)]
  linarith only [mul_pos (sq_pos_of_ne_zero ha) (sq_pos_of_ne_zero hw)]

theorem orbit_side (hf : Rect f) (ha : f 6 ≠ 0) (h : ClosedOrbit f z t) (a b : ℝ) :
    0 < Y (z a)*Y (z b) := by
  let J := fun p => f 6 * Y p
  have ht (u v : ℝ) (hu : 0 ≤ J (z u)) : 0 < J (z v) := by
    obtain ⟨d,hd,he⟩ := h.periodic.exists_mem_Ioc h.pos v u
    rw [he]
    have hr (x : ℝ) : HasDerivAt (J ∘ z) (J (compact f (z x))) x :=
      (Lyap.Yrate (h.ode x)).const_mul (f 6)
    exact FourCycles.Excursion.upcross (f:=J ∘ z) hd.1
      (fun x _ => (hr x).differentiableAt)
      (fun x _ hx => by rw [(hr x).deriv];exact up hf ha (h.interior x).ne' ((mul_eq_zero.mp hx).resolve_left ha)) hu
  have hj : 0 < J (z a)*J (z b) := by
    rcases lt_or_ge (J (z a)) 0 with hh|hh
    · exact mul_pos_of_neg_of_neg hh (lt_of_not_ge (fun hb => hh.not_ge (ht b a hb).le))
    exact mul_pos (ht a a hh) (ht a b hh)
  unfold J at hj
  rw [mul_mul_mul_comm] at hj
  exact pos_of_mul_pos_right hj (mul_self_nonneg _)

theorem orbit_mark (hf : Rect f) (ha : f 6 ≠ 0) (h : ClosedOrbit f z t)
    (hm : FourCycles.Surrounds (range (affine ∘ z)) p) (b : ℝ) : 0 < p.2*Y (z b) := by
  let D : FourCycles.Frame := ⟨(0,-1),(1,0),by norm_num [FourCycles.wedge]⟩
  obtain ⟨k,_,a,he⟩ := D.surrounds_ray hm 1 (by norm_num)
  have hy : Y (z a) = p.2*(z a).2 := by
    apply (div_eq_iff (h.interior a).ne').mp
    change (affine (z a)).2 = p.2
    have hv : affine (z a) = p+k • D.w := by
      calc
        _ = D.point (D.x p) (D.y p+1*k) := he
        _ = D.point (D.x p) (D.y p) + k • D.w := by ext <;> simp [FourCycles.Frame.point] <;> ring
        _ = _ := by rw [D.point_xy]
    rw [hv];simp [D]
  have hs := orbit_side hf ha h a b
  rw [hy,mul_right_comm] at hs
  exact pos_of_mul_pos_left hs (h.interior a).le

theorem away (hf : Rect f) (hk : 1 < f 3) : N.Away (1,0) := by
  apply N.away_node (by simp) (by simp [ang,hom,hf.2.2.1])
  simp [Chambers.turn,radial,hom,hf.2.2.2.1]
  exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hk.le) (zero_lt_one.trans hk).le

theorem sided (hf : Rect f) (ha : f 6 ≠ 0) (hk : 1 < f 3) : N.Sided Y := by
  have hu (a : Space) (hm : a ∈ N.support) (hy : Y a = 0) : 0 < f 6 * Y (compact f a) := by
    have hw : a.2 ≠ 0 := by
      intro h
      exact away hf hk _ hm h (by simpa [wedge,Y] using hy)
    exact up hf ha hw hy
  have he (v : Space) (hv : v ∈ N.knots) : Y v ≠ 0 := by
    intro he; have hh := hu _ (N.knot_mem hv) he
    simp [(N.isSaddle hv).2.1,Y] at hh
  have hr (a b z) (h : N.Track a b z) (t) : HasDerivAt (Y ∘ z) (Y (compact f (z t))) t :=
    Lyap.Yrate (h.orbit.ode t)
  rcases lt_or_gt_of_ne ha with ha|ha
  · apply N.sided_of_down (L:=Y) (fun _ _ => continuousAt_fst.snd) he
      (fun _ _ _ h t => (hr _ _ _ h t).differentiableAt)
    intro _ _ z h t ht
    rw [(hr _ _ _ h t).deriv]
    exact neg_of_mul_pos_right (hu _ (N.track_mem h t) ht) ha.le
  apply N.sided_of_up (L:=Y) (fun _ _ => continuousAt_fst.snd) he
    (fun _ _ _ h t => (hr _ _ _ h t).differentiableAt)
  intro _ _ z h t ht
  rw [(hr _ _ _ h t).deriv]
  exact pos_of_mul_pos_right (hu _ (N.track_mem h t) ht) ha.le

theorem meets (h : N.Pivot p) (hy : N.Sided Y) :
    ∃ q ∈ N.support, 0 < q.2 ∧ Y q = q.2*p.2 := by
  obtain ⟨q,hq,r,_,he⟩ := h.ray (v:=(1,0)) (by simp)
  have hw : Y q = q.2*p.2 := by
    have ht := congrArg Prod.snd he
    simpa [Y,Sense.vector,sub_eq_zero] using ht
  refine ⟨q,hq,lt_of_le_of_ne (N.disk_mem hq).2 ?_,hw⟩
  intro hh
  rw [←hh,zero_mul] at hw
  rcases hy with hy|hy
  · exact (hy _ hq).ne' hw
  exact (hy _ hq).ne hw

theorem network_mark (h : N.Pivot p) (hy : N.Sided Y) (hq : q ∈ N.support) :
    0 < p.2*Y q := by
  obtain ⟨a,ha,hw,he⟩ := meets h hy
  have hh : 0 < Y a*Y q := by
    rcases hy with hy|hy
    · exact mul_pos (hy _ ha) (hy _ hq)
    exact mul_pos_of_neg_of_neg (hy _ ha) (hy _ hq)
  rw [he,mul_assoc] at hh
  exact pos_of_mul_pos_right hh hw.le

theorem chain {a b c : ℝ} (h : 0 < a*b) (hh : 0 < b*c) : 0 < a*c := by
  have := mul_pos h hh
  exact pos_of_mul_pos_left (show 0 < (a*c)*b^2 by linarith only [this]) (sq_nonneg _)

theorem Certificate.return_no (C : Certificate f i) (hf : Rect f) (hk : 1 < f 3) (ha : f 6 ≠ 0)
    (h : ClosedOrbit f z t) (hm : FourCycles.Surrounds (range (affine ∘ z)) p)
    (hi : 0 < i*p.2) : False := C.orbit hf hk h (fun b => chain hi (orbit_mark hf ha h hm b))

theorem Certificate.network (C : Certificate f i) (hf : Rect f) (hk : 1 < f 3) (ha : f 6 ≠ 0)
    (h : N.Pivot p) (hi : 0 < i*p.2)
    (hs : ∀ v, vel f v = 0 → 0 < i*v.2 → 0 ≤ det f v) : False := by
  have hy := sided (N:=N) hf ha hk
  have hh (v : Space) (hv : v ∈ N.support) : 0 < i*v.1.2 := chain hi (network_mark h hy hv)
  have hu (v : Space) (hv : v ∈ N.knots) : v.2 = 0 := by
    have he := N.isSaddle hv
    rcases he.2.2 with ⟨hw,hd⟩|⟨hw,_⟩
    · have hv' : 0 < i*(affine v).2 := by
        change 0 < i*(v.1.2/v.2)
        rw [←mul_div_assoc]
        exact div_pos (hh _ (N.knot_mem hv)) hw
      exact (hd.not_ge (hs _ (finite_zero hw.ne' he.2.1).2 hv')).elim
    exact hw
  obtain ⟨q,hq,hw,_⟩ := meets h hy
  rcases hq with hq|⟨a,b,y,e,s,rfl⟩
  · exact hw.ne' (hu _ hq)
  exact C.track hf hk hh e (hu _ e.left) (hu _ e.right) hw

end Chambers.Chart.Gain
