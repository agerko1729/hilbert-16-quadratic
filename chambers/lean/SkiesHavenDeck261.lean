import SkiesHavenScale261
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Skies.Median.Haven
open Chambers.Affine Trine
open Offset (Raw)
open FourCycles (Params)
structure Deck where
  K:ℝ
  q:ℝ
  s:ℝ
  k:1<K
  tilt:0<q
  narrow:K*q<1
  hs:0<s
namespace Deck
variable (v:Deck) (p:Params)
def B:=2*v.K*v.q-v.K-1
def C:=v.K*(v.K*v.q-1)
def T:=v.B*v.s
def fit:=v.q=p.q ∧ v.C/v.B^2=p.C
def raw:Raw:=⟨v.q,v.B,v.C,v.T*(1-p.A),v.T*v.B*p.e,v.T^2*p.j,v.T*v.s*(p.A/(1+2*v.q))⟩
def J:=(v.raw p).e-v.K*(v.raw p).d
def H:=(v.raw p).d+2*v.q*v.J p
def L:=(v.raw p).j+v.K*(v.raw p).g+v.H p*v.J p-v.q*(v.J p)^2
def z:=v.q*v.L p
def j:=v.L p-v.K*v.z p
def D:=v.J p-2*v.K*v.H p
def A:=v.K*v.H p+v.D p
def left:=1-(2*v.K-1)*v.q
def invert:Raw:=⟨v.K,v.left*v.L p, -v.j p*v.z p,v.D p,-v.H p*v.j p-v.A p*v.z p,
  -(v.raw p).g+v.z p-v.A p*v.H p,1⟩
def M:Matrix2:=((v.K,-1),(v.j p,v.z p))
def shift:Plane:=(v.A p,v.H p)
def map:Plane→Plane:=fun x=>act (v.M p) x+v.shift p
def back (m:Plane):Plane:=(v.H p-m.2+v.q*(m.1+v.K*m.2-v.J p),(m.1+v.K*m.2-v.J p)/v.L p)
theorem negative:v.B<0:=by unfold B;linarith only [v.k,v.narrow]
theorem clock:v.T<0:=mul_neg_of_neg_of_pos v.negative v.hs
theorem direct:determinant (v.M p)=v.L p:=by unfold determinant wedge M j;dsimp;ring
theorem view (m:Plane):v.map p m=(v.K*m.1+v.j p*m.2+v.A p, -m.1+v.z p*m.2+v.H p):=by
  ext <;>simp [map,M,shift,act]
theorem ascent (m:Plane):(v.map p m).1+v.K*(v.map p m).2-v.J p=v.L p*m.2:=by
  rw [v.view];unfold j A D;dsimp;ring
theorem map_back (hl:v.L p≠0) (m:Plane):v.map p (v.back p m)=m:=by
  rw [v.view];unfold back j z A D
  ext <;>dsimp <;>field_simp <;>ring
theorem back_map (hl:v.L p≠0) (m:Plane):v.back p (v.map p m)=m:=by
  rw [back,v.ascent,mul_div_cancel_left₀ _ hl,v.view]
  ext <;>simp [z];ring
end Deck
end Chambers.Skies.Median.Haven