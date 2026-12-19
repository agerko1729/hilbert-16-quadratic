import ReefConvex261
open Set Filter Function
open scoped Topology ContDiff
noncomputable section
namespace Chambers.Rock.Reef
open Offset (Raw)
variable {q B C d τ:ℝ}
open FourCycles.Confinement (Signed ZeroTrace HasRay LyapOrder)
variable {z:Space} {w:Site} {i:Kind}
namespace Tie
open Chambers.Affine
variable {a b r:ℝ}
def H (r d τ:ℝ):=fieldAt (-1/4) (-5/2*r) (15/4*r^2) d τ
def P (a b r:ℝ):=r*(a+15*b/4)-a+b/4
def E (a b r:ℝ):=a-b/4-1+r
def dual (a b d τ:ℝ):=H (b/(4*a)) (d/a^2) (-τ/a)
def M (a b r:ℝ):Matrix2:=((1/(4*a),1/b),(15*r/(4*a),-r/b))
def o (a b r:ℝ):=mark-act (M a b r) mark
theorem negative (ha:0<a) (hb:0<b) (hr:0<r):Affine.determinant (M a b r)<0:=by
  have ht:Affine.determinant (M a b r)= -(4*r/(a*b)):=by unfold Affine.determinant M Affine.wedge;dsimp;field_simp;ring
  rw [ht];exact neg_neg_of_pos (by positivity)
theorem raw_eq (x y:ℝ):vel (H r d τ) (x-1,y+1)=
    ((1+τ)*x-(1+τ+d)*y-x^2/4-(5*r/2)*x*y+(15*r^2/4)*y^2,x-y+x*y):=by
  ext <;> simp [H,fieldAt,raw,Raw.make,vel,hom] <;> ring
set_option maxHeartbeats 1200000 in
theorem law (ha:0<a) (hb:0<b) (hp:d=P a b r) (he:τ=E a b r) (x y:ℝ):
    vel (dual a b d τ) (act (M a b r) (x-1,y+1)+o a b r)=
      (-1/a) • act (M a b r) (vel (H r d τ) (x-1,y+1)):=by
  have ht:act (M a b r) (x-1,y+1)+o a b r=((x+15*r*y)/(4*a)-1,(x-r*y)/b+1):=by
    ext <;> simp [o,act,M,mark] <;> ring
  rw [ht,dual,raw_eq,raw_eq,hp,he]
  ext <;> simp [act,M,P,E] <;> field_simp <;> ring
theorem pushes (ha:0<a) (hb:0<b) (hr:0<r) (hp:d=P a b r) (he:τ=E a b r):
    Pushes (M a b r) (o a b r) ((-1/a) • H r d τ) (dual a b d τ):=by
  apply Binest.push_vel (negative ha hb hr).ne
  intro z
  rw [show vel ((-1/a) • H r d τ) z=(-1/a) • vel (H r d τ) z from smul_hom ..,act_scale]
  have ht: z=(z.1+1-1,z.2-1+1):=by simp
  rw [ht];exact law ha hb hp he _ _
end Tie
end Chambers.Rock.Reef