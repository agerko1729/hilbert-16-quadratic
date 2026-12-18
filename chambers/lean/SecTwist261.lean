import SecShear261

/-! A small clockwise rotation of the earlier field makes
its comparison with the transported field strict, even on
the fixed rays of the deformation. -/
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.SecWeak.Contact.Motion
open Chambers.Affine Node.Elliptic Wheel
variable {m : Motion} {d s t b u v : ℝ} {p : Plane}

theorem shear_pos (ht : 0<t) (hb : 0≤b) (htb : t*b<1) (hn : u≠0 ∨ v≠0) :
    0<b*u^2+t*(u^2+v^2+b*u*v) := by
  have he : 0<u^2+v^2 := by
    rcases hn with hn|hn
    · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero hn) (sq_nonneg _)
    exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero hn)
  linarith only [mul_nonneg hb (sq_nonneg (u+t*v)),
    mul_nonneg (add_nonneg ht.le hb) (sq_nonneg u),mul_pos ht he,
    mul_nonneg (mul_nonneg ht.le (sub_nonneg.mpr htb.le)) (sq_nonneg v)]

def twist (g : Coeff) : ℝ → Coeff := Wheel.mix g (leftPair g clockwise)

theorem twist_vel (g : Coeff) (t : ℝ) (q : Plane) :
    vel (twist g t) q=vel g q+t • act clockwise (vel g q) := by
  rw [twist,mix_vel,SaddleForm.vel_left]

theorem shear_turn (ht : 0<t) (hb : 0≤b) (htb : t*b<1) (hp : p≠0)
    (hn : u • p+v • perp p≠0) :
    let x := u • p+v • perp p
    0<wedge (x+t • act clockwise x) (u • p+(v+b*u) • perp p) := by
  have h : u≠0 ∨ v≠0 := by by_contra! hh;simp [hh.1,hh.2] at hn
  have he := mul_pos (sq_pos hp) (shear_pos ht hb htb h)
  dsimp only
  convert he using 1
  simp [wedge,act,clockwise,perp,Affine.sq];ring

theorem Road.strict (h : m.Road s) (hd : d≤m.D 0) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ p, p≠0 → vel (twist (m.model 0 d) t) (m.swap s 0 p)≠0 →
      0<wedge (vel (twist (m.model 0 d) t) (m.swap s 0 p))
        (fderiv ℝ (m.swap s 0) p (vel (m.model s (m.D s)) p)) := by
  obtain ⟨M,hM,hw⟩ := h.bound_shear hd
  filter_upwards [eventually_mem_nhdsWithin,(eventually_lt_nhds (inv_pos.mpr hM)).filter_mono
    nhdsWithin_le_nhds] with t ht hsmall p hp hn
  have ht : 0<t := ht
  let q := m.swap s 0 p
  have hq : q≠0 := swap_ne h.last h.first hp
  obtain ⟨b,hb,he⟩ := hw p hp
  have ht' : t*b<1 := (mul_le_mul_of_nonneg_left hb.2 ht.le).trans_lt
    ((mul_lt_mul_of_pos_right hsmall hM).trans_eq (inv_mul_cancel₀ hM.ne'))
  have hi : 0<m.ratio s 0 p := div_pos (Map.factor_pos h.last hp) (Map.factor_pos h.first hq)
  have ho : vel (m.model 0 d) q≠0 := by
    intro hv
    apply hn
    change vel (twist (m.model 0 d) t) q=0
    simp [twist_vel,hv,act_zero]
  let u := m.radial 0 q
  let v := 1-m.φ 0 d q
  have hx : vel (m.model 0 d) q=u • q+v • perp q := expansion h.first hq d
  have hy : 1-m.φ s (m.D s) p=v+b*u := by
    change m.φ 0 d q-m.φ s (m.D s) p=b*u at he
    unfold v;linarith only [he]
  rw [transported h hp,hy,wedge_scale₂]
  apply mul_pos hi
  change 0<wedge (vel (twist (m.model 0 d) t) q) (u • q+(v+b*u) • perp q)
  rw [twist_vel,hx]
  exact shear_turn ht hb.1 ht' hq (hx ▸ ho)

end Chambers.SecWeak.Contact.Motion
