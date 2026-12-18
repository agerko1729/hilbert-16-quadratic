import WallCorner261
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Sct.Hold.Wall.Params
open Chambers.Affine Cut
variable (p:Params) (z:ℝ)
def aid:=jet (p.base z) 0 p.m 1
def kick (e:ℝ) (x:Plane):=p.vector z x+e • p.aid z x
def amend (x:Plane):=reaction (p.base z) (p.aid z) (stage 0) x
def joint (q:ℝ×Plane):=p.effect z (p.vector z) q.2+q.1 • p.amend z q.2
theorem peg (e:ℝ):p.kick z e (1,0)=p.vector z (1,0):=by simp [kick,aid,Hold.peg]
variable {p z} {x:Plane}
theorem room.help (h:p.room z x):ContDiffAt ℝ 1 (p.aid z) x:=Hold.smooth _ _ _ _ h.2
theorem room.go (h:p.room z x) (e:ℝ):ContDiffAt ℝ 1 (p.kick z e) x:=
  h.smooth.add (h.help.const_smul e)
theorem room.effect_eq (h:p.room z x) (e:ℝ):p.effect z (p.kick z e) x=p.joint z (e,x):=by
  have hd:=(h.smooth.differentiableAt one_ne_zero).hasFDerivAt.add
    ((h.help.differentiableAt one_ne_zero).hasFDerivAt.const_smul e)
  change HasFDerivAt (p.kick z e) _ x at hd
  unfold joint amend effect
  dsimp only
  rw [stage_reaction,stage_reaction,stage_reaction,hd.fderiv,show changeAt 0 x=0 from sub_self _]
  ext <;>simp [Lyap.homD,kick] <;>ring
theorem room.amended (h:p.room z x):
    wedge (p.amend z x) (vel (p.base z).W x)=x.2^2*bonus (p.base z) p.m x:=by
  let P:=p.base z
  have hh:=djet P 0 p.m 1 h.2
  have he:reaction P (p.aid z) (stage (E 0)) x=Hold.M 0 x+p.amend z x:=by
    unfold amend;rw [stage_reaction,stage_reaction,show changeAt 0 x=0 from sub_self _,rate]
    change _=Hold.M 0 x+(0-Lyap.homD P.W _ _+fderiv ℝ (p.aid z) x (vel P.W x))
    abel
  have hw:wedge (Hold.M 0 x) (vel P.W x)=x.2^2*Hold.form P 0 x:=by
    rw [Glide.force];simp [Hold.M,Hold.form,inner,wedge,Glide.F,Glide.Q,Glide.T,Glide.I,Glide.c,SecWeak.D];ring
  change wedge (reaction P (p.aid z) _ _) _=_ at hh
  rw [he] at hh
  change wedge (p.amend z x) (vel P.W x)=x.2^2*bonus P p.m x
  unfold main amount wedge at *
  simp only [Prod.fst_add,Prod.snd_add] at hh
  linear_combination hh-hw
theorem room.cjoint (h:p.room z x):ContinuousAt (p.joint z) (0,x):=by
  have hu:ContinuousAt (p.amend z) x:=creact (p.base z) 0 (p.aid z) h.help
  exact (h.cont.comp_of_eq continuousAt_snd rfl).add (continuousAt_fst.smul
    (hu.comp_of_eq continuousAt_snd rfl))
end Chambers.Sct.Hold.Wall.Params