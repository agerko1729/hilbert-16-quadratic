import JettyBounds261
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Jetty.Triangle
variable {v w:Space} {x y l u s b K:ℝ}
structure Ring (v:Space) (l u:ℝ) where
  pos:0<r v
  i:Wing v l u
  j:Wing (flip v) l u
namespace Wing
variable (i:Wing v l u) (h:Basis v)
def vel (y:ℝ):=i.X y-turn v y
def value (y:ℝ):=(i.vel y)^2/2
theorem velocity (hy:y∈Ioo l u):0 < i.vel y:=by
  apply sub_pos.mpr
  apply (div_lt_iff₀ (i.bot.trans hy.1)).mpr
  have hp:=i.pos _ hy
  unfold Q at hp;linarith only [hp]
theorem reg:ContinuousOn i.value (Icc l u):=
  (((i.cont.sub (continuousOn_const.div continuousOn_id (fun _ hy=>(i.bot.trans_le hy.1).ne'))).pow 2).div_const 2)
theorem ends:i.value l=0 ∧ i.value u=0:=by simp [value,vel,i.low,i.high]
include h in
theorem derivative (hy:y∈Ioo l u):HasDerivAt i.value
    ((-2*H v*i.value y+r v*(y-1)*(1+e v/y)*i.vel y+P v y (turn v y))/y) y:=by
  have hp:=i.bot.trans hy.1
  have hq:=i.pos y hy
  let d:ℝ:=g v/y^2
  have ht:HasDerivAt (turn v) d y:=by
    apply ((hasDerivAt_const y (-g v)).div (hasDerivAt_id' y) hp.ne').congr_deriv
    simp [d]
  have ha:HasDerivAt i.vel (P v y (i.X y)/Q v y (i.X y)-d) y:=(i.law y hy).sub ht
  apply ((ha.pow 2).div_const 2).congr_deriv
  simp only [Nat.cast_ofNat,Nat.reduceSub,pow_one]
  have he:Q v y (i.X y)=y*i.vel y:=by unfold Q vel turn;field_simp;ring
  have hu:=i.velocity hy
  rw [he]
  unfold value d
  field_simp
  unfold vel turn P
  simp only [show g v=lag v*e v from rfl,←h.stick]
  field_simp;ring
end Wing
namespace Ring
variable (w:Ring v l u)
def width (y:ℝ):=w.i.X y+w.j.X y
def mark (y:ℝ):=(w.i.value y-w.j.value y)/r v
theorem sum (y:ℝ):w.width y=w.i.vel y+w.j.vel y:=by unfold width Wing.vel;rw [flip_turn];ring
theorem positive (hy:y∈Ioo l u):0<w.width y:=by rw [w.sum];exact add_pos (w.i.velocity hy) (w.j.velocity hy)
theorem reg:ContinuousOn w.mark (Icc l u):=(w.i.reg.sub w.j.reg).div_const _
theorem ends:w.mark l=0 ∧ w.mark u=0:=by simp [mark,w.i.ends,w.j.ends]
theorem derivative (h:Basis v) (hy:y∈Ioo l u):HasDerivAt w.mark
    (((y-1)*(1+e v/y)*w.width y-2*H v*w.mark y)/y) y:=by
  apply (((w.i.derivative h hy).sub (w.j.derivative h.reverse hy)).div_const _).congr_deriv
  rw [flip_H,flip_e,flip_r,flip_turn,flip_P,w.sum]
  have hp:=w.i.bot.trans hy.1
  have hr:=w.pos
  unfold mark;field_simp;ring
end Ring
end Chambers.Jetty.Triangle