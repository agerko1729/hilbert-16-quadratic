import AscendBasinTurn261
import WheelSafe261

/-! Horizontal returns commute with translation of the model mark. -/
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Ascend.Basin.Turn
open FourCycles Confinement
open Chambers.Affine
open Bautin (model)
variable {p : Params} {m : Plane} {x : ℝ}

def central (p : Params) (m : Plane) : Coeff :=
  ![0,1-p.A+2*p.q*m.1+m.2,m.1+2*p.C*m.2+p.e,p.q,1,p.C,0,m.2,m.1,0,1,0]
theorem translate (he : p.field.eval m=0) : Pushes Id2 (-m) (model p) (central p m) := by
  apply Binest.push_vel (by norm_num [Affine.determinant,Affine.wedge,Id2])
  intro z
  rw [act_id,act_id]
  have hx := congrArg Prod.fst he
  have hy := congrArg Prod.snd he
  simp [Params.field,Field.eval,Poly.eval] at hx hy
  apply Prod.ext <;> simp [vel,hom,central,model]
  · linear_combination -hx
  linear_combination -hy

theorem centered (he : p.field.eval m=0) (z : Plane) :
    (field (central p m)).eval (z-m)=p.field.eval z := by
  have hv := (translate he).forward z
  simpa only [act_id,←sub_eq_add_neg,←field_eval,model_field] using hv

theorem launch_shift (m : Plane) (x : ℝ) : launch m x-m=launch 0 x := by simp [launch]

theorem carry (he : p.field.eval m=0) (hx : HasRay p.field m x) :
    HasRay (field (central p m)) 0 x ∧ rayReturn (field (central p m)) 0 x=rayReturn p.field m x := by
  let F := field (central p m)
  have hv (r : ℝ) : F.eval (launch 0 r)=p.field.eval (launch m r) := by
    rw [←launch_shift m r];exact centered he _
  have hh : F.FirstHit (markRay 0) (launch 0 x) (launch 0 (rayReturn p.field m x)) := by
    obtain ⟨T,hT,z,h₀,h₁,hz,hn⟩ := hx.hit
    refine ⟨T,hT,fun t => z t-m,by simp only [h₀,launch_shift],by simp only [h₁,launch_shift],?_,?_⟩
    · intro t ht
      rw [show F.eval (z t-m)=_ from centered he _]
      exact (hz t ht).sub_const m
    intro t ht
    simpa [markRay_iff] using hn t ht
  have hr := rayReturn_eq hx.pos' hh
  refine ⟨⟨hx.pos,hr.symm ▸ hx.pos',?_,?_,hr.symm ▸ hh⟩,hr⟩
  · rw [hv];exact hx.start
  rw [hr,hv];exact hx.stop

theorem carry_hit (he : p.field.eval m=0) (hx : x∈hits p.field m) :
    x∈hits (field (central p m)) 0 ∧
      deriv (Confinement.delta (field (central p m)) 0) x=deriv (δ p m) x := by
  have hv : Confinement.delta (field (central p m)) 0 =ᶠ[𝓝 x] δ p m := by
    have hh : ∀ᶠ y in 𝓝 x,HasRay p.field m y :=
      (continuousAt_const.prodMk continuousAt_id).eventually (hx.1.family he).2
    filter_upwards [hh] with y hy
    exact congrArg (·-y) (carry he hy).2
  exact ⟨⟨(carry he hx.1).1,hv.self_of_nhds.trans hx.2⟩,hv.deriv_eq⟩

end Chambers.Ascend.Basin.Turn
