import SctCutSafe261

/-! A pair of affine factors at the simultaneous
    collision. Moving the pole away from the double
    vertex makes its quadratic residual definite. -/
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Sct.Cut
variable (P : Base) (r : ℝ)

structure Large : Prop where
  a : 0<P.a
  b : P.b=P.a*r^2
  h : P.h=2*P.a*r
  d : 0≤P.d
  pos : 0<r
  off : 1≤P.b-P.d*r

def reach := (P.a+1)*r-P.d
def scale := reach P r/(1+r^2)
def bend := (P.b-P.d*r-1)/reach P r
def drift := (-P.mass+P.d*r)/reach P r
def load := r*(P.a+P.b)/reach P r
def ramp (μ f : ℝ) : Plane := (scale P r*(-μ*r-f),scale P r*(-μ+f*r))
def cross (p : Plane) : Plane := (scale P r*(r*p.1+p.2),scale P r*(-p.1+r*p.2))
def shape (μ f : ℝ) (p : Plane) :=
  f*(μ-1)*p.1^2+(μ^2-μ+f*(drift P r-f))*p.1*p.2-
     (μ*(bend P r+f)+f*load P r)*p.2^2

variable {P r}

theorem Large.length (h : Large P r) : 0<reach P r := by
  apply pos_of_mul_pos_left (b:=r) _ h.pos.le
  unfold reach; linarith only [h.off,h.b,sq_nonneg r]

theorem Large.scores (h : Large P r) :
    0≤bend P r ∧ 1≤load P r ∧ bend P r+drift P r<0 := by
  have hb : 1≤P.b := by linarith only [h.off,mul_nonneg h.d h.pos.le]
  refine ⟨div_nonneg (sub_nonneg.mpr h.off) h.length.le,(le_div_iff₀ h.length).mpr ?_,?_⟩
  · unfold reach;linarith only [mul_le_mul_of_nonneg_left hb h.pos.le,h.d]
  unfold bend drift;rw [←add_div]
  exact div_neg_of_neg_of_pos (by unfold Base.mass;linarith only [h.a,hb]) h.length

theorem Large.cross_ne (h : Large P r) {p : Plane} (hp : p≠0) : cross P r p≠0 := by
  have hc : 0<scale P r := div_pos h.length (by positivity)
  intro he
  have h₁:= (mul_eq_zero.mp (show scale P r*(r*p.1+p.2)=0 from congrArg Prod.fst he)).resolve_left hc.ne'
  have h₂:= (mul_eq_zero.mp (show scale P r*(-p.1+r*p.2)=0 from congrArg Prod.snd he)).resolve_left hc.ne'
  apply hp
  have hh : 1+r^2≠0 := by positivity
  apply Prod.ext
  · change p.1=0;apply mul_left_cancel₀ hh;linear_combination r*h₁-h₂
  change p.2=0;apply mul_left_cancel₀ hh;linear_combination h₁+r*h₂

theorem Large.ramp (h : Large P r) (μ : ℝ) :
    v P (2*load P r-1+μ) (ramp P r 1 0)=ramp P r μ (drift P r) := by
  ext <;> simp only [v,Cut.ramp,scale,load,drift] <;>
    field_simp [h.length.ne'] <;> unfold reach Base.mass <;> rw [h.b] <;> ring

set_option maxHeartbeats 1200000 in
theorem Large.residual (h : Large P r) (μ f : ℝ) (p : Plane) :
    R P (Cut.ramp P r μ f) p=shape P r μ f (cross P r p) := by
  simp [R,shape,Cut.ramp,cross,Angle.along,Affine.perp,Base.W,hom,SecWeak.S]
  unfold scale bend drift load
  field_simp [h.length.ne']
  unfold reach Base.mass;rw [h.b,h.h];ring

theorem Large.cert (h : Large P r) : ∃ e w, Cert P e w := by
  obtain ⟨ha,hv,hd⟩ := h.scores
  let D:=drift P r
  have hn : D<0 := by linarith only [ha,hd]
  let q := fun μ => -(μ*(bend P r+D)+D*load P r)
  have hq : 0<q 1 := by
    unfold q D;linarith only [hd,mul_neg_of_neg_of_pos hn (zero_lt_one.trans_le hv)]
  have hx : Continuous (fun μ => -4*D*q μ-μ^2*(1-μ)) := by unfold q;fun_prop
  have hz : 0< -4*D*q 1-(1:ℝ)^2*(1-1) := by linarith only [mul_neg_of_neg_of_pos hn hq]
  obtain ⟨μ,hu,he⟩ := ((show ∀ᶠ x in 𝓝[<] (1:ℝ), x∈Ioo 0 1 from Ioo_mem_nhdsLT zero_lt_one).and
    ((hx.continuousAt.eventually_const_lt hz).filter_mono nhdsWithin_le_nhds)).exists
  have hg : SecWeak.Gap (D*(μ-1)) (q μ) (μ^2-μ) := by
    refine ⟨mul_pos_of_neg_of_neg hn (sub_neg.mpr hu.2),?_⟩
    linarith only [mul_pos he (sub_pos.mpr hu.2)]
  refine ⟨2*load P r-1+μ,Cut.ramp P r 1 0,by linarith only [hu.1,hv],?_,?_⟩
  · rw [h.ramp]
    intro p hp
    rw [h.residual]
    convert hg.pos (h.cross_ne hp) using 1
    unfold shape SecWeak.D q D;ring
  intro p
  rw [h.residual,shape]
  linarith only [mul_nonneg ha (sq_nonneg (cross P r p).2)]

end Chambers.Sct.Cut