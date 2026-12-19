import RockSlide261
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Rock
open FourCycles Confinement One.Stable Ascend
open Perturb (coefficients)
open Offset (Raw)
open Tests (Ceiling chart spec)
variable {p:Raw} {F:FourCycles.Field} {m:Plane} {x y:ℝ}
variable {f:Coeff} {l u r:ℝ}
open Chambers.Affine (act Pushes Id2)
structure Roof (p:Raw) (m:Plane):Prop where
  left: -(1/2)<p.q
  right:p.q<0
  strong:0≤(chart p).score
  green:0<p.g
  high:0<m.2
  side:0<p.B → 0<tr p.make m
def loose (f:Coeff):Raw:=⟨f 3,f 4,f 5,f 1-2*f 3*f 8-f 4*f 7,f 2-2*f 5*f 7-f 4*f 8,
  (vel f (-f 8,-f 7)).1,f 6-f 7*f 8⟩
def offset (f:Coeff):Plane:=(f 8,f 7)
def Flat (f:Coeff):Prop:=f 9=0 ∧ f 10=1 ∧ f 11=0
theorem extract (hf:Flat f):Pushes Id2 (offset f) f (loose f).make:=by
  apply Binest.push_vel
  · norm_num [Id2,Affine.determinant,Affine.wedge]
  intro z
  rw [Affine.act_id,Affine.act_id]
  ext <;> simp [loose,Raw.make,vel,hom,offset,hf.1,hf.2.1,hf.2.2] <;> ring
theorem loose_tr (hf:Flat f) (m:Plane):tr (loose f).make (m+offset f)=tr f m:=by
  simpa only [Affine.act_id] using ((extract hf).eigenvalues m).1
def gain (f:Coeff) (m:Plane) (a b:ℝ):Coeff:=
  ![f 0-a*m.2^2-b*m.1*m.2,f 1,f 2,f 3,f 4+b,f 5+a,f 6,f 7,f 8,f 9,f 10,f 11]
@[simp] theorem gain_zero (f:Coeff) (m:Plane):gain f m 0 0=f:=by ext j;fin_cases j <;> simp [gain]
theorem gain_reg (f:Coeff) (m:Plane):Continuous (fun z:ℝ×ℝ=>gain f m z.1 z.2):=by
  apply continuous_pi
  intro j;fin_cases j <;> simp [gain] <;> fun_prop
theorem gain_zero_at (hm:vel f m=0) (a b:ℝ):vel (gain f m a b) m=0:=by
  rw [←hm]
  ext <;> simp [vel,hom,gain];ring
theorem hyper_lower (hh:3≤((field f).hyperbolicNest m).encard):
    ∀ᶠ g in 𝓝 f,vel g m=0 → 3≤((field g).nest m).encard:=by
  have hi:3≤((field f).nest m).encard:=hh.trans (encard_mono (fun _ h=>h.1))
  have hm:Affine.occupied f m:=encard_ne_zero.mp (ne_of_gt ((by norm_num:(0:ℕ∞)<3).trans_le hi))
  obtain ⟨e⟩:=Retention.continuation (Affine.occupied_good hm)
  have ht:=Affine.physical_params.tendsto f
  filter_upwards [ht.eventually (Retention.persists (n:=3) e hh),ht.eventually e.unique] with g hg he hi
  rw [←(he m e.memU).1 ((field_eval ..).trans hi),Flow.field_coefficients] at hg
  exact hg.trans (encard_mono (fun _ h=>h.1))
end Chambers.Rock