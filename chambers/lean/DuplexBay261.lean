import DuplexLow261

/-! On the positive-degree opposite-root slice, positivity
of the nullcline velocity between the two trace roots rules
out finite singularities. A tangent-line test works on both
outer half-lines. -/
open Set
noncomputable section
namespace Chambers.Fence.Two
open FourCycles (Params)
variable {p : Params} {x y : ℝ}

def asRaw (p : Params) : Offset.Raw := ⟨p.q,1,p.C,1-p.A,p.e,p.j,p.A/(1+2*p.q)⟩
def model (p : Params) := (asRaw p).make
theorem spec (p : Params) : field (model p)=p.field := by simp [field,model,asRaw,Offset.Raw.make,Params.field]

structure Bay (p : Params) : Prop where
  q : 0<p.q
  k : 0<p.k
  A : 0<p.A
  gap : 1+4*p.k*p.C<0
structure Hub (p : Params) : Prop extends Bay p where
  enter : ∀ y∈Icc (-1) p.A, y≠0 → 0<p.R y

theorem Bay.lt (h : Bay p) : p.q<1 := sub_pos.mp h.k
theorem Bay.range (h : Bay p) : p.saddleRange := p.saddleRange_of_positive h.A h.q h.lt
theorem Bay.oval (h : Bay p) : Oval (asRaw p) :=
  ⟨h.q,h.lt,by simpa [asRaw,Params.k] using h.gap,div_pos h.A (by linarith only [h.q])⟩
theorem Bay.t (h : Bay p) : 0<p.t := by unfold Params.t;have := h.q;positivity
theorem Bay.C (h : Bay p) : p.C<0 := by
  by_contra! hc
  linarith only [mul_nonneg h.k.le hc,h.gap]
theorem Bay.flip (h : Bay p) : Bay p.flipped := ⟨h.q,h.k,one_div_pos.mpr h.A,h.gap⟩
theorem Hub.flip (h : Hub p) : Hub p.flipped := by
  refine ⟨h.toBay.flip,fun y hy he => ?_⟩
  rw [p.flipped_R h.A.ne']
  have hk := mul_le_mul_of_nonneg_left hy.1 h.A.le
  have hh := (le_div_iff₀ h.A).mp hy.2
  exact div_pos (h.enter _ ⟨by linarith only [hh],by linarith only [hk]⟩ (mul_ne_zero (neg_ne_zero.mpr h.A.ne') he))
    (sq_pos_of_pos h.A)

def slope (p : Params) (y : ℝ) :=
  -2*p.q*(p.A*p.t)^2/y^3+(1-p.A)*(p.A*p.t)/y^2+2*p.C*y+p.e
def bend (p : Params) (y : ℝ) := p.C+p.t*(p.A-1+p.q*p.t+2*p.q*p.t*p.A/y)/y^2

theorem tangent (h : Bay p) (hy : y≠0) :
    p.R p.A=p.R y+(p.A-y)*slope p y+(p.A-y)^2*bend p y := by
  unfold Params.R slope bend
  rw [p.xNull_eq,p.xNull_eq]
  field_simp [h.A.ne'];ring
theorem negative (h : Bay p) (hy : p.A≤y) : bend p y<0 := by
  have ht : p.t*(1+2*p.q)=1 := by unfold Params.t;exact inv_mul_cancel₀ (by linarith only [h.q])
  have hq : 0<2*p.q*p.t := mul_pos (mul_pos (by norm_num) h.q) h.t
  have hp := h.A.trans_le hy
  have he : 2*p.q*p.t*p.A/y ≤ 2*p.q*p.t :=
    (div_le_iff₀ hp).mpr (mul_le_mul_of_nonneg_left hy hq.le)
  have hd : p.A-1+p.q*p.t+2*p.q*p.t*p.A/y ≤ y-p.k*p.t := by
    unfold Params.k; linarith only [ht,hy,he]
  have hv : 0<4*p.k := mul_pos (by norm_num) h.k
  have hm : p.C*y^2+p.t*(y-p.k*p.t)<0 := by
    apply neg_of_mul_neg_right _ hv.le
    nlinarith only [mul_neg_of_neg_of_pos h.gap (sq_pos_of_pos hp),sq_nonneg (y-2*p.k*p.t)]
  have hj : p.t*(p.A-1+p.q*p.t+2*p.q*p.t*p.A/y)/y^2< -p.C :=
    (div_lt_iff₀ (sq_pos_of_pos hp)).mpr (by linarith only [hm,mul_le_mul_of_nonneg_left hd h.t.le])
  unfold bend;linarith only [hj]

theorem Hub.front (h : Hub p) : 0<p.R p.A := h.enter _ ⟨by linarith only [h.A],le_rfl⟩ h.A.ne'
theorem Hub.slope (h : Hub p) (hy : 0<y) (hr : p.R y=0) : p.A<y ∧ Two.slope p y<0 := by
  have ho : p.A<y := by
    by_contra! hn
    exact (h.enter _ ⟨by linarith only [hy],hn⟩ hy.ne').ne' hr
  have ht := tangent h.toBay hy.ne'
  rw [hr] at ht
  have hh := mul_nonpos_of_nonneg_of_nonpos (sq_nonneg (p.A-y)) (negative h.toBay ho.le).le
  exact ⟨ho,neg_of_mul_pos_right (by linarith only [ht,hh,h.front]) (sub_nonpos.mpr ho.le)⟩

theorem det_eq (_h : Bay p) (hy : y≠0) : det (model p) (p.xNull y,y)= -y*slope p y := by
  simp [det,model,asRaw,Offset.Raw.make,p.xNull_eq,slope];field_simp;ring

theorem Hub.upper (h : Hub p) {m : Plane} (hz : p.field.eval m=0) (hy : 0<m.2) :
    0<det (model p) m ∧ 0<p.field.trace m := by
  have he := Tests.data h.toBay.range hz hy
  obtain ⟨ha,hd⟩ := h.slope hy he.1
  have hc : m=(p.xNull m.2,m.2) := by
    refine Prod.ext ?_ rfl
    change m.1=p.xNull m.2
    have hk := congrArg Prod.snd hz
    rw [p.field_eval] at hk
    change m.1*m.2+p.A/(1+2*p.q)=0 at hk
    rw [p.xNull_eq,eq_div_iff hy.ne']
    unfold Params.t
    rw [div_eq_mul_inv] at hk
    linarith only [hk]
  refine ⟨?_,?_⟩
  · rw [hc,det_eq h.toBay hy.ne']
    exact mul_pos_of_neg_of_neg (neg_neg_of_pos hy) hd
  rw [he.2,Params.h]
  exact div_pos (mul_pos (sub_pos.mpr ha) (by linarith only [hy])) hy
end Chambers.Fence.Two
