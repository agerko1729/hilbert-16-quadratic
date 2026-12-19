import SpringDepth261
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
structure Law (p:Raw) (M N:ℝ):Prop where
  pos:0<M
  nz:p.B≠0
  first:p.d= -p.B*(M+N)
  second:(1+2*p.q)*p.g= -p.B*M*N
def spike (p:Raw) (N:ℝ):Coeff:=![-p.B*N,0,p.B,0,0,0,0,0,0,0,0,0]
theorem action (u:Plane):Affine.wedge (vel (spike p N) m) u=gate N p.B m.2*u.2:=by
  simp [Affine.wedge,vel,hom,spike,gate];left;ring
theorem trace (h:Law p M N) (hy:0<m.2):tr p.make m=gain M N p.B m.2+(1+2*p.q)*(vel p.make m).2/m.2:=by
  simp [Raw.make,vel,hom,tr,gain,gate,h.first]
  field_simp
  linear_combination -h.second
theorem shift (h:Law p M N) (hy:0<m.2) (he:vel p.make m=0):tr p.make m=gain M N p.B m.2:=by
  rw [trace h hy,he];simp
variable (p M N)
def amount (m:Plane):=depth M N p.B (1+2*p.q) m.2
def price (m:Plane):=gain M N p.B m.2*amount p M N m
variable {p M N}
theorem local_rate {z:ℝ→Plane} (h:Law p M N) (hy:0<(z t).2) (hv:HasDerivAt z (vel p.make (z t)) t):
    HasDerivAt (amount p M N ∘ z) (Affine.wedge (vel (spike p N) (z t)) (vel p.make (z t))-
      price p M N (z t)+tr p.make (z t)*amount p M N (z t)) t:=by
  have hd:=depth_D (N:=N) (B:=p.B) (k:=1+2*p.q) h.pos hy
  have hu:HasDerivAt (fun t=>(z t).2) (vel p.make (z t)).2 t:=hv.snd
  apply (hd.comp t hu).congr_deriv
  rw [action,trace h hy]
  unfold price amount;ring
theorem priced (h:Law p M N) (hy:inside M N m.2):0≤price p M N m:=by
  by_cases ha:m.2=M
  · simp [price,gain,ha]
  exact (fertile h.pos hy h.nz ha).le
theorem local_price (h:Law p M N) (hy:0<m.2):ContinuousAt (price p M N) m:=by
  unfold price amount
  apply ContinuousAt.mul
  · unfold gain gate;fun_prop (disch:=positivity)
  exact (depth_D h.pos hy).continuousAt.comp_of_eq continuousAt_snd rfl
theorem rising (he:vel p.make m=0) (hy:0<m.2) (hx:0<x):0<(V ((p.make,m),x)).2:=by
  have hu:=congrArg Prod.snd he
  simp [Surge.Fold.Book.V,Surge.Fold.point,launch,vel,hom,Raw.make] at hu ⊢
  nlinarith only [hu,mul_pos hy hx]
end Chambers.Rock.Spring