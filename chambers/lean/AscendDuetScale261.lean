import AscendDuetBoard261

/-! Both cofactor tests in the opposite-root profile. -/
open Set
noncomputable section
namespace Chambers.Ascend.Duets
open FourCycles (Params)
open Bautin.Sky
open Bautin.Sky.Press (north)
variable {p : Params} {b : FourCycles.Positive.Profile} (w : LargerSide p)
    (h : FourCycles.Positive.Represents p b)

def τ (p : Params) := (1+2*p.q)*p.k*north p-p.q
def B (p : Params) := 1-τ p
def J (p : Params) := (1+3*p.q)/(1+p.q)
def unit (p : Params) := τ p / (p.k*(1+2*p.q)^2)
def angle (p : Params) (f : ℝ) := (p.q+τ p*f)/(p.k*(1+2*p.q))

include w
theorem width : 0<τ p ∧ τ p<1/2 := by
  have hq := w.left
  have hk : 0<p.k := sub_pos.mpr w.right
  have ht := (north_facts w).2.1
  unfold gain at ht
  unfold τ
  constructor
  · linarith only [(div_lt_iff₀ (show 0<1+2*p.q by positivity)).mp (sub_pos.mp ht)]
  have hu : p.k*north p<1/2 := by
    have hp := Real.sqrt_pos.mpr w.contrast
    unfold north
    field_simp
    rw [mul_comm p.k 4]
    linarith only [hp]
  linarith only [mul_lt_mul_of_pos_left hu (show 0<1+2*p.q by positivity)]

theorem bounds : 1/2<B p ∧ B p<1 ∧ 1<J p ∧ J p<2 ∧ 0<unit p := by
  obtain ⟨ha,hb⟩ := width w
  have hq := w.left
  have hk : 0<p.k := sub_pos.mpr w.right
  unfold B J unit
  refine ⟨by linarith,by linarith,(lt_div_iff₀ (by positivity)).mpr (by linarith),
    (div_lt_iff₀ (by positivity)).mpr (by linarith [w.right]),by positivity⟩

theorem eq_one : angle p 1=north p := by
  have hq := w.left
  have hk : 0<p.k := sub_pos.mpr w.right
  unfold angle τ
  field_simp;ring

theorem theta : -p.θ=B p*unit p := by
  have hq := w.left
  have hk : 0<p.k := sub_pos.mpr w.right
  have hi := (north_facts w).1
  unfold railA at hi
  rw [←eq_one w] at hi
  unfold angle at hi
  unfold B unit Params.θ
  field_simp at hi ⊢
  linarith only [hi]

theorem angular (f : ℝ) : railA p (angle p f)=unit p*(f-1)*(B p-τ p*f) := by
  have he := theta w
  have hq := w.left
  have hk : 0<p.k := sub_pos.mpr w.right
  unfold Params.θ B unit at he
  unfold railA angle unit B
  field_simp at he ⊢
  linarith only [he]

include h in
theorem horizontal (f : ℝ) :
    res p (angle p f) 0=unit p*(B p*b.ρ*b.S-p.A*J p*f) ∧
    railB p (angle p f)=unit p*(2*(1-p.A)*f-B p*(b.S-b.ρ)) := by
  have he := congrArg (fun v : Base => v.2.1) (lift_eq w.hp h)
  have hj := congrArg (fun v : Base => v.2.2) (lift_eq w.hp h)
  change _-p.θ*(b.ρ-b.S)=p.e at he
  change _-p.θ*b.ρ*b.S=p.j at hj
  have hq := w.left
  have hk := sub_pos.mpr w.right
  have ht : p.θ= -(B p*unit p) := by linarith only [theta w]
  constructor
  · unfold res
    rw [←hj,ht]
    simp only [off,dip,g,angle,unit,J,Params.k]
    field_simp;ring
  unfold railB
  rw [←he,ht]
  simp only [off,angle,unit,weight,Params.k]
  field_simp;ring

include h in
theorem residual (f y : ℝ) :
    res p (angle p f) y=unit p*((f-1)*(B p-τ p*f)*y^2+
      (2*(1-p.A)*f-B p*(b.S-b.ρ))*y+B p*b.ρ*b.S-p.A*J p*f) := by
  rw [res_expand,angular w,(horizontal w h f).1,(horizontal w h f).2]
  ring

end Chambers.Ascend.Duets
