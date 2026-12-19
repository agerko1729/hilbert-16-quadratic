import RockTwin261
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
structure Both (F:FourCycles.Field) (m:Plane):Prop where
  two:∃ x∈hits F m,∃ y∈hits F m,x<y ∧ deriv (D F m) x≠0 ∧ deriv (D F m) y≠0
theorem test (hm:m∈(field f).good) (hh:(field f).T (1,0)=0) (ht:tr f m≠0)
    (h:Ceiling (field f) m) (hc:Curved (field f) m) (ha:Switch (field f) m l u)
    (hb:Switch (field f) m r x) (hu:u≤r):Both (field f) m:=by
  obtain ⟨a,ha',hia⟩:=ha.root hm.1
  obtain ⟨b,hb',hib⟩:=hb.root hm.1
  have hl:= (ha'.2.trans_le hu).trans hb'.1
  have he:∀ z∈hits (field f) m,z=a ∨ z=b:=by
    intro z hz;rw [(exact_two hh hm ht h hia hib hl.ne).1] at hz;exact hz
  exact ⟨a,hia,b,hib,hl,
    ha.simple hm.1 hc ha' hia (fun y hy h=>(he y h).resolve_right ((hy.2.trans_le hu).trans hb'.1).ne),
    hb.simple hm.1 hc hb' hib (fun y hy h=>(he y h).resolve_left ((ha'.2.trans_le hu).trans hy.1).ne')⟩
theorem Both.cover (a:Both (field f) m) (hm:m∈(field f).good) (hh:(field f).T (1,0)=0)
    (ht:tr f m≠0) (h:Ceiling (field f) m) (hu:Corners.Room f m):
    ¬neutral f ∧ Affine.sizes f m=(2,2):=by
  obtain ⟨x,hx,y,hy,hl,h₁,h₂⟩:=a.two
  obtain ⟨h,hc⟩:=exact_two hh hm ht h hx hy hl.ne
  refine ⟨precise hu hh ?_,by simp only [Affine.sizes,hu.all,hc]⟩
  intro r hr
  rw [h] at hr
  rcases hr with rfl|rfl
  · exact h₁
  exact h₂
theorem Roof.check (h:Roof p m) (hc:0<p.C) (ht:tr p.make m≠0)
    (hm:m∈(field p.make).good) (a:Both (field p.make) m):Corners.Loaded 2 p.make m:=by
  have hh:(field p.make).T (1,0)=0:=by simp [field,Raw.make,Field.T,Field.quad,Poly.quad,Poly.eval]
  have hu:Corners.Room p.make m:=⟨Corners.ChamberTag h.right hc rfl rfl rfl,(field_eval ..).symm.trans hm.1,(good_det hm).trans_eq (field_det ..)⟩
  obtain ⟨hn,he⟩:=a.cover hm hh ht h.ceiling hu
  have ha:((field p.make).nest m).encard=2:=congrArg Prod.snd he
  exact ⟨h.live hc ht hn ha.ge,hu.zero,h.high,ht,he⟩
end Chambers.Rock