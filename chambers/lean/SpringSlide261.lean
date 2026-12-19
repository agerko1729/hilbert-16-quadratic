import SpringFamily261
open Set Filter Function
open scoped Topology ContDiff
noncomputable section
namespace Chambers.Rock.Spring
open Offset (Raw)
open FourCycles Confinement One.Stable Ascend
open Ascend.Basin.Peak (tail tail_le)
open Ascend.Basin.Vale (passes passage pace)
open Surge.Fold (Book point)
open Surge.Fold.Book (W V)
open Ascend.Basin.Shove (Key)
variable {f:Coeff} {p:Raw} {m:Plane} {G:Set Plane} {x y s t M N:ℝ} {v:Key}
def slide (p:Raw) (N t:ℝ):Raw:={p with e:=p.e-t*p.B,j:=p.j+t*p.B*N}
def eqX (p:Raw) (y:ℝ):= -p.g/y
def well (p:Raw) (y:ℝ):=(vel p.make (eqX p y,y)).1
theorem neutralp (b:DoubleParams):well (Rock.pos b) y=b.R y:=by
  rw [Surge.R]
  simp [well,eqX,Raw.make,Rock.pos,DoubleParams.chart,Ascend.rawOf,vel,hom,Surge.clock,div_eq_mul_inv];ring
theorem neutraln (b:Params):well (Rock.neg b) y=b.R y:=by
  simp [well,eqX,Raw.make,Rock.neg,Params.R,Params.xNull,vel,hom,div_eq_mul_inv];ring
theorem free:well (slide p N t) y=well p y-t*gate N p.B y:=by
  simp [well,eqX,Raw.make,vel,hom,gate,slide];ring
theorem anchor:well (slide p N t) N=well p N:=by simp [free,gate]
theorem Family.moves (h:Family p M N) (t:ℝ):Family (slide p N t) M N:=by
  rcases h with ⟨b,hb,rfl,rfl,rfl⟩|⟨b,hb,hs,rfl⟩
  · let c:Params:={b with e:=b.e-t*1,j:=b.j+t*1*(-1)}
    have hu:LeastSide c:=⟨hb.pos,hb.left,hb.right,hb.theta⟩
    exact .inl ⟨c,hu,rfl,rfl,rfl⟩
  let a:DoubleParams:={b with e:=b.e-t*(-1),j:=b.j+t*(-1)*N}
  have he:slide (Rock.pos b) N t=Rock.pos a:=rfl
  have hk:a.K=b.K:=rfl
  have hv:a.R N=b.R N:=by rw [←neutralp,←he,anchor,neutralp]
  have ht:sides a M N:=by
    rcases hs with ⟨h,h₁,h₂⟩|⟨h,h₁,h₂⟩
    · exact .inl ⟨h,h₁.trans hk.symm,by rwa [DoubleParams.V,hk,←h₁,hv,h₁]⟩
    exact .inr ⟨h.trans hk.symm,h₁,by rwa [DoubleParams.U,hk,←h₁,hv,h₁]⟩
  exact .inr ⟨a,⟨hb.hp,hb.hq,hb.hQ,hb.hL⟩,ht,he⟩
def line (p:Raw) (N t:ℝ):Coeff:=(slide p N t).make
@[simp] theorem begin (p:Raw) (N:ℝ):slide p N 0=p:=by simp [slide]
@[simp] theorem start (p:Raw) (N:ℝ):line p N 0=p.make:=by rw [line,begin]
theorem relay (p:Raw) (N t s:ℝ):slide (slide p N t) N s=slide p N (t+s):=by simp [slide];constructor <;>ring
theorem cut (p:Raw) (N:ℝ):line p N=fun t=>p.make+t • (-spike p N):=by
  ext t i
  fin_cases i <;> simp [line,slide,spike,Raw.make] <;> ring
theorem grade (p:Raw) (N:ℝ):ContDiff ℝ ω (line p N):=by rw [cut];fun_prop
theorem flow (p:Raw) (N t:ℝ):HasDerivAt (line p N) (-spike p N) t:=by
  rw [cut];simpa only [one_smul] using ((hasDerivAt_id' t).smul_const (-spike p N)).const_add p.make
end Chambers.Rock.Spring