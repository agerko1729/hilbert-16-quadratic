import RichNetwork261
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Twin.Pair
open Chambers.Affine Wheel
open Sct.Rich.Axis (Point)
variable (a:Pair)
def swapAxis : Matrix2 := ((0,1/(1-a.ρ)),(-a.g,0))
def pivotAxis : Plane := (0,-a.ρ/(1-a.ρ))
variable {a}
theorem Good.ordinate (h:a.Good) : 0<1-a.ρ ∧ 0<1+a.ρ := by
  constructor <;>nlinarith only [h.2.2]
def axisModel (h:a.Skeleton) (hb:0<a.β) (he:a.μ=0) : Point :=
  ⟨a.c/a.g,a.β*(1-a.ρ),-a.g*a.v*(1-a.ρ)^2,-(1+a.ρ)/(1-a.ρ),
    div_pos (by simpa [cross,he] using h.cross) h.good.1,mul_pos hb h.good.ordinate.1,
    mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (neg_neg_of_pos h.good.1) h.good.2.1)
      (sq_pos_of_pos h.good.ordinate.1),
    div_neg_of_neg_of_pos (neg_neg_of_pos h.good.ordinate.2) h.good.ordinate.1⟩
theorem Good.turn_axis (h:a.Good) : 0<determinant a.swapAxis := by
  simp [determinant,wedge,swapAxis]
  exact mul_pos (inv_pos.mpr h.ordinate.1) h.1
theorem Skeleton.axes (h:a.Skeleton) (hb:0<a.β) (he:a.μ=0) :
    Pushes a.swapAxis a.pivotAxis (a.form (-a.β)) (axisModel h hb he).f := by
  refine ⟨h.good.turn_axis.ne',fun z=>?_⟩
  have hg:=h.good.1.ne'
  have hr:=h.good.ordinate.1.ne'
  ext <;>simp [ext_apply,swapAxis,pivotAxis,act,hom,pairH,form,Point.f,axisModel,he] <;>field_simp <;>ring
theorem Skeleton.flat (h:a.Skeleton) (hb:0<a.β) (he:a.μ=0) : Hopf.Clean (a.form (-a.β)) (1,0) := by
  let q:=axisModel h hb he
  have hh:=h.axes hb he
  have hi: (1:ℝ)^2=1:=by norm_num
  obtain ⟨hf,hl⟩:=h.inf (-a.β)
  have hq:=Frames.transport hh hf
  have hs:=h.simple (-a.β)
  have hl':=((Node.Elliptic.direct_tags hh hf h.good.turn_axis).1).symm.trans hl
  refine ⟨a.root hi,a.regular_axis h.good hi,by simp [rate],hs,hf,?_,?_,?_⟩
  · exact fun hg=>q.no_circuit hq (simple_push hh hs) hl' (hh.orbital.carry_circuit hg)
  · intro z T hz
    obtain ⟨w,R,hw,_⟩:=Lift.of_periodic (hh.conjugacy.periodic hz.projects)
    exact q.no_orbit hw
  intro p hp hd he'
  rcases h.marks hp hd with hp|hp
  · exact hp
  rw [hp,rate] at he'
  linarith only [hb,he']
end Chambers.Twin.Pair