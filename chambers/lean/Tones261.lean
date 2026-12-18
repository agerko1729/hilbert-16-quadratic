import Weight261
import Gauge261
open Set Function Filter
open scoped Topology
noncomputable section
namespace Chambers.Signs
open Chambers.Affine
abbrev Spot := Coeff × Plane
abbrev Color := Bool × Bool
variable {f : Coeff} {m u v w : Plane} {x : Spot}

def tint (x : Spot) (v : Plane) : Color :=
  (decide (Sector.pole x.1 v < 0), decide (0 < weight x.1 x.2 v))

def spins (u v w : Plane) := wedge u v * wedge v w * wedge w u

theorem scale_weight (f : Coeff) (m v : Plane) (t : ℝ) :
    weight f m (t • v) = t^6 * weight f m v := by
  have h₁ : mate f m (t • v) = t • mate f m v := by rw [mate,mate,act_scale]
  have h₂ (q : Plane) : hom f (t • q) 0 = t^2 • hom f q 0 := by ext <;> simp [hom] <;> ring
  unfold weight aux
  rw [h₁,h₂,scale_w]
  have he : turn f (t • v) = t^3*turn f v := by simp [turn]; ring
  rw [he]; ring

theorem tint_scale {t : ℝ} (ht : t ≠ 0) : tint x (t • v) = tint x v := by
  have hg : 0 < t^6 := by positivity
  simp [tint,Sector.scale_p,scale_weight,mul_neg_iff,hg,hg.not_gt,mul_pos_iff_of_pos_left hg]

theorem spins_scale {a b c : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) :
    spins (a • u) (b • v) (c • w) < 0 ↔ spins u v w < 0 := by
  have he : spins (a • u) (b • v) (c • w) = (a*b*c)^2 * spins u v w := by
    simp only [spins,scale_w]; ring
  have ht := sq_pos_of_ne_zero (mul_ne_zero (mul_ne_zero ha hb) hc)
  rw [he]
  simp [mul_neg_iff,ht,ht.not_gt]

theorem near_sign {X : Type*} [TopologicalSpace X] {p : X} {g : X → ℝ}
    (hc : ContinuousAt g p) (hn : g p ≠ 0) : ∀ᶠ y in 𝓝 p, g y < 0 ↔ g p < 0 := by
  rcases lt_or_gt_of_ne hn with h|h
  · filter_upwards [hc.eventually_lt_const h] with y hy
    simp [h,hy]
  filter_upwards [hc.eventually_const_lt h] with y hy
  simp [h.not_gt,hy.not_gt]

theorem near_tint (hp : Sector.pole x.1 v ≠ 0) (hw : weight x.1 x.2 v ≠ 0) :
    ∀ᶠ q in 𝓝 (x,v), tint q.1 q.2 = tint x v := by
  have h : Continuous (fun p : Spot × Plane => Sector.pole p.1.1 p.2) := by
    unfold Sector.pole turn radial hom; fun_prop
  have h' : Continuous (fun p : Spot × Plane => -weight p.1.1 p.1.2 p.2) := by
    unfold weight aux mate turn wedge hom act adj jac; fun_prop
  filter_upwards [near_sign (p:=(x,v)) h.continuousAt hp,
    near_sign (p:=(x,v)) h'.continuousAt (neg_ne_zero.mpr hw)] with q ha hb
  simp only [neg_lt_zero] at hb
  simp only [tint,ha,hb]

theorem trace_mate (f : Coeff) (m v : Plane) : mate f m v = tr f m • v - act (jac f m) v := by
  ext <;> simp [mate,act,adj,jac,tr] <;> ring

theorem center_weight (f : Coeff) (m v : Plane) :
    weight (center f m) 0 v = (tr f m)⁻¹^4 * weight f m v := by
  have hh := Wall.jac_center f m m v
  have ht := (Wall.eigen_center f m m).2
  rw [sub_self] at hh ht
  have hm : mate (center f m) 0 v = (tr f m)⁻¹ • mate f m v := by
    rw [trace_mate,trace_mate,hh,ht,smul_sub,smul_smul]
  have h := change_spec Id2 (-m) f id_pos.ne'
  have he := h.angular_derivative v (perp v)
  have hr := h.boundary ((tr f m)⁻¹ • mate f m v)
  have hd : determinant Id2 = 1 := by norm_num [determinant,Id2,wedge]
  simp only [act_id,dang_turn,hd,one_mul] at he
  simp only [act_id] at hr
  unfold weight aux
  rw [hm,Affine.center,smul_turn,smul_hom,he,hr]
  simp [wedge,hom]
  ring

theorem center_root (ht : 0 < tr f m) : root (center f m) v ↔ root f v := by
  simp [root,Sector.center_angle,ht.ne']

theorem center_tint (ht : 0 < tr f m) : tint (center f m,0) v = tint (f,m) v := by
  have hp := inv_pos.mpr ht
  simp [tint,Sector.center_pole,center_weight,-inv_pow,mul_neg_iff,(pow_pos hp 2).not_gt,
    pow_pos hp 2,mul_pos_iff_of_pos_left (pow_pos hp 4)]

end Chambers.Signs
