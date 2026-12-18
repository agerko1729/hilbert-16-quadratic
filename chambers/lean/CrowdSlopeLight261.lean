import CrowdSecHold261
/-! The slopes of the off-axis equilibria are the roots
of a quadratic. Their signed traces are read from an
affine function on its sublevel interval. -/
open Set
noncomputable section
namespace Chambers.Fence.Crowd.Bench
open Chambers.Affine SecPair.Base
variable (P : SecPair.Base) (y z : ℝ)
def cone := P.a*z^2-(P.d-P.r*P.u)*z+P.v
def bias := 1-P.a-2*P.v
def lamp := P.d*z+bias P
def slope := (shore P y).1/y
def Lit := ∀z,cone P z≤0 → 0<lamp P z
theorem origin_spin (p : Plane) : tr P.W p=P.d*p.1+bias P*p.2 := by
  simp [tr,W,SecWeak.S,bias];ring
variable {P y z} (w : Lobe P)
include w
theorem ray (hy : eqn P y=0) : slope P y*y=(shore P y).1 := div_mul_cancel₀ _ (w.axisoff hy)
theorem solve (hy : eqn P y=0) : cone P (slope P y)=0 := by
  have he := (w.zeros _).mpr hy
  have hv := congrArg (fun p:Plane=>(shore P y).1*p.1+y*p.2) he
  have hn := w.axisoff hy
  simp [vel,hom,W,SecWeak.S,show (shore P y).2=y from rfl] at hv
  rw [←ray w hy] at hv
  apply (mul_eq_zero.mp (show y^3*cone P (slope P y)=0 from ?_)).resolve_left (pow_ne_zero _ hn)
  unfold cone d SecPair.Base.h SecWeak.H at *
  linear_combination -hv
theorem sign (hy : eqn P y=0) : tr P.W (shore P y)=y*lamp P (slope P y) := by
  rw [origin_spin,←ray w hy];unfold lamp;change _+bias P*y=_;ring
theorem pair_roots : ∃y z,y<0 ∧ 0<z ∧ eqn P y=0 ∧ eqn P z=0 := by
  obtain ⟨y,hy⟩ := w.appears
  have hn := w.axisoff hy
  let z:= -P.a/(chief P*y)
  have hch:=w.chief_pos
  have he : eqn P z=0 := by
    unfold eqn z;field_simp
    unfold eqn at hy
    linear_combination -P.a*hy
  rcases lt_or_gt_of_ne hn with h|h
  · exact ⟨y,z,h,div_pos_of_neg_of_neg (neg_neg_of_pos w.peg) (mul_neg_of_pos_of_neg hch h),hy,he⟩
  exact ⟨z,y,div_neg_of_neg_of_pos (neg_neg_of_pos w.peg) (mul_pos hch h),h,he,hy⟩
theorem order {a b : ℝ} (ha : a<0) (hb : 0<b) : slope P a<slope P b := by
  have hv (t : ℝ) (ht : t≠0) : slope P t=(1/t+P.r*P.u)/arm P := by
    unfold slope shore;field_simp
  rw [hv _ ha.ne,hv _ hb.ne']
  exact div_lt_div_of_pos_right (add_lt_add_left ((one_div_neg.mpr ha).trans (one_div_pos.mpr hb)) _) w.ap
theorem cone_at : cone P P.r<0 := by
  rw [show cone P P.r= -W₀ P*(P.r^2+1) by unfold cone W₀ a d SecWeak.A;ring]
  exact mul_neg_of_neg_of_pos (neg_neg_of_pos w.wp) (by positivity)
theorem lamp_at : 0<lamp P P.r := by
  have hv : lamp P P.r=P.r^2-P.x*P.r+P.u+3*W₀ P := by unfold lamp bias d W₀ a SecWeak.A;ring
  rw [hv];nlinarith only [w.wp,w.definite,sq_nonneg (2*P.r-P.x)]
theorem between (h₁ : cone P y=0) (h₂ : cone P z=0) (h : y<z) {s : ℝ}
    (hs : cone P s≤0) : s∈Icc y z := by
  have hv : cone P s=P.a*(s-y)*(s-z) := by
    apply mul_left_cancel₀ (sub_pos.mpr h).ne'
    unfold cone at *
    linear_combination (z-s)*h₁+(s-y)*h₂
  rw [hv] at hs
  constructor
  · exact le_of_not_gt fun hh => hs.not_gt (mul_pos_of_neg_of_neg
      (mul_neg_of_pos_of_neg w.peg (sub_neg.mpr hh)) (sub_neg.mpr (hh.trans h)))
  exact le_of_not_gt fun hh=>hs.not_gt (mul_pos (mul_pos w.peg (sub_pos.mpr (h.trans hh))) (sub_pos.mpr hh))

theorem light (h : Dark P.W 0) (hd : P.d≤0) : Lit P := by
  obtain ⟨y,z,hy,hz,h₁,h₂⟩:=pair_roots w
  have hk {s : ℝ} (hs : cone P s≤0) := between w (solve w h₁) (solve w h₂) (order w hy hz) hs
  have hm {a b : ℝ} (hh : a≤b) : lamp P b≤lamp P a := add_le_add_left (mul_le_mul_of_nonpos_left hh hd) _
  have he : 0<lamp P (slope P y) := (lamp_at w).trans_le (hm (hk (cone_at w).le).1)
  have hs : 0<lamp P (slope P z) := by
    by_contra! hn
    have ha:=(w.zeros y).mpr h₁
    have hb:=(w.zeros z).mpr h₂
    have hh:= h _ _ (fun e=>hy.ne (congrArg Prod.snd e)) (fun e=>hz.ne' (congrArg Prod.snd e))
      ha hb (w.additional ha) (w.additional hb)
      (by rw [sign w h₁];exact (mul_neg_of_neg_of_pos hy he).le)
      (by rw [sign w h₂];exact mul_nonpos_of_nonneg_of_nonpos hz.le hn)
    exact (hy.trans hz).ne (congrArg Prod.snd hh)
  exact fun _ ht=>hs.trans_le (hm (hk ht).2)

theorem dark (h : Lit P) : Dark P.W 0 := by
  have hs (p : Plane) (hp : p≠0) (hz : vel P.W p=0) (hd : 0<det P.W p) (ht : tr P.W p≤0) :
      ∃y<0,eqn P y=0 ∧ p=shore P y := by
    rcases w.split hz with ha|ha|ha
    · exact (hp ha).elim
    · rw [ha] at hd;exact (w.post.2.not_gt hd).elim
    rw [ha] at hz ht
    have he:=(w.zeros _).mp hz
    have hq:=h _ (solve w he).le
    rw [sign w he] at ht
    exact ⟨_,(nonpos_of_mul_nonpos_left ht hq).lt_of_ne (w.axisoff he),he,ha⟩
  intro p q hp hq ha hb hd he ht hv
  obtain ⟨y,hy,h₁,rfl⟩:=hs p hp ha hd ht
  obtain ⟨z,hz,h₂,rfl⟩:=hs q hq hb he hv
  congr 1
  by_contra! hh
  have h : chief P*y*z= -P.a := by
    apply mul_left_cancel₀ (sub_ne_zero.mpr hh)
    unfold eqn at h₁ h₂
    linear_combination z*h₁-y*h₂
  linarith only [h,w.peg,mul_pos_of_neg_of_neg (mul_neg_of_pos_of_neg w.chief_pos hy) hz]
end Chambers.Fence.Crowd.Bench
