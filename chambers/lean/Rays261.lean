import MetricPole261

/-! The angular polynomial detects every saddle on the screen. -/
open Set Filter
noncomputable section
namespace Chambers.Network.Screen
open Chambers.Affine Chambers.Polar
variable {f g : Coeff} {N : Network f} {G : Space → Plane}
    (C : N.Screen g G) {a b q : Space} {z : ℝ → Space}
include C

theorem xn (hq : q ∈ N.support) : xval G q ≠ 0 := (C.pos _ hq).ne'

theorem cont (hq : q ∈ N.support) : ContinuousAt (slope G) q :=
  C.sky.cont.snd.continuousAt.div C.sky.cont.fst.continuousAt (C.xn hq)

theorem coord (hq : q ∈ N.support) : G q = (xval G q,xval G q*slope G q) := by
  apply Prod.ext (by rfl)
  change (G q).2 = xval G q * ((G q).2 / xval G q)
  field_simp [C.xn hq]

theorem mn (hq : q ∈ N.support) : 0 ≤ invdist G q :=
  div_nonneg (disk_mem hq).2 (C.pos _ hq).le

theorem mp (hq : q ∈ N.support) (hw : q.2 ≠ 0) : 0 < invdist G q :=
  div_pos (lt_of_le_of_ne (disk_mem hq).2 hw.symm) (C.pos _ hq)

theorem height (hq : q ∈ N.support) : q.2 = xval G q * invdist G q := by
  unfold invdist
  field_simp [C.xn hq]

theorem loc (hq : q ∈ N.support) :
    low G q = ((invdist G q)⁻¹,(invdist G q)⁻¹*slope G q) := by
  rw [low,C.coord hq]
  simp [invdist,div_eq_mul_inv,mul_comm,mul_left_comm]

theorem free {r : ℝ} (hq : q ∈ N.support) (hr : slope G q = r) (hh : H g r = 0) :
    K g r ≠ 0 := by
  intro hk
  have he := C.axial (1,r) (by simp) (by simpa using inactive C.base r hk hh)
  apply he.ne hq
  rw [C.coord hq,hr]
  unfold wedge
  ring

theorem active {m r : ℝ} (hq : q ∈ N.support) (hr : slope G q = r)
    (he : speed g m r = 0) : K g r ≠ 0 := by
  intro hk
  exact C.free hq hr (by simpa [speed,hk] using he) hk

theorem knot (hq : q ∈ N.knots) :
    signed g (slope G q) = 0 ∧ 0 < deriv (signed g) (slope G q) := by
  have ht := N.knot_mem hq
  by_cases hw : q.2 = 0
  · obtain ⟨_,ha,hr⟩ := C.sky.top _ hq hw
    rw [C.coord ht,angular_slope] at ha
    rw [C.coord ht] at hr
    have hh := (mul_eq_zero.mp ha).resolve_left (pow_ne_zero _ (C.xn ht))
    exact ⟨by simp [signed,hh],boundary_index hh (C.free ht rfl hh) hr⟩
  obtain ⟨hv,hd⟩ := C.sky.knot _ hq hw
  have hm := C.mp ht hw
  rw [C.loc ht] at hv hd
  obtain ⟨hr,hh,_⟩ := zero_data C.base (inv_ne_zero hm.ne') hv
  have hu : speed g (invdist G q) (slope G q) = 0 := by rw [speed_eq _ hm.ne',hr,mul_zero]
  have hz : signed g (slope G q) = 0 := by simp [signed,hh]
  exact ⟨hz,(speed_index C.base hm (C.active ht rfl hu) hu hz).2.mp hd⟩

theorem source (hq : q ∈ N.support) : hom g (G q) q.2 =
    (xval G q^2 * pull g (invdist G q) (slope G q),
     xval G q^2 * (Q g (slope G q)+invdist G q*B g (slope G q))) := by
  obtain ⟨ha,hb⟩ := Chart.constants C.base
  rw [C.coord hq,C.height hq]
  ext <;> simp [hom,ha,hb,pull,A,B,P,Q] <;> ring

theorem urate (e : N.Track a b z) (t : ℝ) : HasDerivAt (slope G ∘ z)
    (xval G (z t) * speed g (invdist G (z t)) (slope G (z t))) t := by
  have hp := N.track_mem e t
  have ht := (C.sky.Y e t).div (C.sky.X e t) (C.xn hp)
  apply ht.congr_deriv
  rw [C.source hp,C.coord hp]
  unfold pull speed H K
  field_simp [C.xn hp]
  ring

theorem mrate (e : N.Track a b z) (t : ℝ) : HasDerivAt (invdist G ∘ z)
    (-xval G (z t) * invdist G (z t) * pull g (invdist G (z t)) (slope G (z t))) t := by
  have hp := N.track_mem e t
  have ht := (e.orbit.W t).div (C.sky.X e t) (C.xn hp)
  apply ht.congr_deriv
  rw [C.source hp,C.coord hp]
  unfold compact
  dsimp only
  rw [C.height hp]
  field_simp [C.xn hp]
  ring

theorem track_ne {r : ℝ} (e : N.Track a b z) (t : ℝ) (hr : slope G (z t) = r)
    (hd : signed g r = 0) : speed g (invdist G (z t)) r ≠ 0 := by
  intro he
  have hp := N.track_mem e t
  by_cases hw : (z t).2 = 0
  · have hv := C.sky.equator _ _ _ e t hw
    have hh : H g r = 0 := by simpa [speed,invdist,hw] using he
    rw [C.coord hp,angular_slope,hr,hh,mul_zero] at hv
    exact hv rfl
  have hh := (speed_index C.base (C.mp hp hw) (C.active hp hr he) he hd).1
  apply C.sky.moving _ _ _ e t hw
  rw [C.loc hp,hr]
  exact hh

theorem mobile (e : N.Track a b z) : ∃ t, slope G (z t) ≠ slope G a := by
  by_contra! hv
  have he : slope G ∘ z = fun _ => slope G a := funext hv
  have hp := N.track_mem e 0
  have hd := (C.urate e 0).deriv
  rw [he,deriv_const,hv] at hd
  exact C.track_ne e 0 (hv 0) (C.knot e.left).1 ((mul_eq_zero.mp hd.symm).resolve_left (C.xn hp))

end Chambers.Network.Screen