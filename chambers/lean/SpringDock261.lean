import SpringFlow261
import SpringGeneric261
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
open Slope (Ray Strict)
def Access (f:Coeff):=Reef.Rest (reflect f)
theorem Access.prepend {g:Coeff} (h:Access g) (hj:JoinedIn U f g):Access f:=Reef.Rest.prepend h (reflected_path _ hj)
def Fire (f:Coeff):=∃p M N r m,Family p M N ∧ Ray p r ∧ Strict p r ∧ carries f p m
structure Dock (f:Coeff) (p:Raw) (M N:ℝ) (m:Plane):Prop extends Land f p M N m where
  pos:0<det p.make m
  flat:tr p.make m=0
  cold:¬Fire f
namespace Dock
variable (h:Dock f p M N m)
include h
theorem seat:m.2=M:=(h.family.hopf h.zero h.up h.flat).1
theorem room:Corners.Room p.make m:=⟨h.family.degree,h.zero,h.pos⟩
theorem blocked {r:ℝ} (hr:Ray p r) {z:Plane} (hz:Slope.Hot p r z):False:=by
  obtain ⟨t,⟨n,hn⟩,ht⟩:=Slope.aboard h.toLand h.pos hr hz
  exact h.cold ⟨_,M,N,r,n,h.family.moves _,hr.slides ..,ht,hn⟩
theorem guarded (w:Fleet f p m) (hw:w.Slide N):w.Guarded:=by
  by_contra hh
  obtain ⟨z,hz,hg⟩:=w.danger h.room hh
  obtain ⟨r,hr⟩:=Slope.ray h.family.leading.1 h.family.leading.2.1
  obtain ⟨hy,ha⟩:=Slope.nearHit hg hw h.family hr
  have h₁:=hy.lt_of_ne (h.family.root hz.1).1.symm
  have ht:0<tr p.make z:=by
    apply hz.2.2.lt_of_ne
    intro he
    have ha: z.2=m.2:=(h.family.hopf hz.1 h₁ he.symm).1.trans h.seat.symm
    have hh:z=m:=Prod.ext (by rw [(h.family.root hz.1).2.1,(h.family.root h.zero).2.1,ha]) ha
    exact h.pos.not_ge (hh ▸ hz.2.1.le)
  exact h.blocked hr ⟨hz.1,hz.2.1,ht,h₁,ha⟩
end Dock
theorem route (h:Family p M N) (hd:Double p m) (hv:Stout p M N):
    Fire p.make ∨ ∃u a,Dock p.make u M N a:=by
  by_cases he:Fire p.make
  · exact .inl he
  obtain ⟨t,_,ht⟩:=arrive h hd
  obtain ⟨a,ha⟩:=ht.endmark
  rcases ha.nonneg.eq_or_lt with hp|hp
  · obtain ⟨hM,hk⟩:=ht.family.hopf ha.zero ha.up hp.symm
    have hu:slide p N t=tip p M N:=by rw [h.consumes,sub_eq_zero] at hk;rw [tip,hk]
    have hw:a=base p M:=Prod.ext (by rw [(ht.family.root ha.zero).2.1,hM];rfl) hM
    have h₀:det (slide p N t).make a≠0:=by rw [hu,hw];exact hv
    have hj:0≤det (slide p N t).make a:=by linarith only [ha.bound,sq_nonneg (tr (slide p N t).make a)]
    exact .inr ⟨_,a,ha,hj.lt_of_ne h₀.symm,hp.symm,he⟩
  obtain ⟨r,hr⟩:=Slope.ray ht.family.leading.1 ht.family.leading.2.1
  obtain ⟨s,⟨b,hb⟩,hs⟩:=Slope.earlier ha hp hr
  exact .inl ⟨_,M,N,r,b,ht.family.moves _,hr.slides ..,hs,hb⟩
def Wet (f:Coeff):=∃p M N m,Dock f p M N m
theorem reaches (h:Family p M N) (hd:Double p m):∃g,JoinedIn U p.make g ∧ (Fire g ∨ Wet g):=by
  obtain ⟨b,n,hb,hs,hh,hj⟩:=start_any h hd
  rcases route hb hh hs with hu|⟨u,a,ha⟩
  · exact ⟨_,hj,.inl hu⟩
  exact ⟨_,hj,.inr ⟨_,_,_,_,ha⟩⟩
end Chambers.Rock.Spring