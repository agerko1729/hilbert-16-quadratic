import SkiesHavenBoundary261
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Skies.Median.Haven
open Chambers.Affine Trine
open Offset (Raw)
open FourCycles (Params)
open FourCycles.Perko
theorem unique_roots {c:FourCycles.Perko.Chart} (v u:c.Roots):v=u:=by
  have h₁:=mul_left_cancel₀ v.B_ne (v.sum.symm.trans u.sum)
  have h₂: v.s*v.r=u.s*u.r:=by
    apply mul_left_cancel₀ v.B_ne
    simpa only [←mul_assoc] using v.prod.symm.trans u.prod
  have he:(v.r-u.r)*(v.r+u.s)=0:=by linear_combination h₂-v.r*h₁
  have hr:=sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_right (add_pos v.hr u.hs).ne')
  have hs:v.s=u.s:=by linarith only [hr,h₁]
  cases v;cases u;cases hr;cases hs;rfl
theorem params_eq {b c:Raw} (u:(Tests.chart b).Roots) (v:(Tests.chart c).Roots) (he:b=c):u.params=v.params:=by
  subst b;rw [unique_roots u v]
namespace Deck.Installed
variable {v:Deck} {p:Params} {w:Data} (h:v.Installed p w)
include h
theorem coincide:h.coast.par=p:=by
  have he:=params_eq h.coast.ray (v.normalize p h.go h.quay.A) h.pole_raw
  exact he.trans (v.exact_model p h.go h.quay.A)
theorem order_sign:∃u>0,Hopf.first (Bautin.model p) (Ascend.vertex p)= -u*ell w:=by
  have he:=h.coast.order_sign rfl h.weak
  rwa [h.coincide] at he
theorem Wake_iff:Wake w↔∃G,p.field.PeriodicOrbit G:=by
  let c:=h.pole.frame h.h
  let d:=h.coast.ray.change
  constructor
  · rintro ⟨G,hG⟩
    have hv:∃K,h.pole.c.field.PeriodicOrbit K:=by
      unfold Pole.c;rw [←Tests.spec];exact ⟨_,c.conjugacy.periodic hG.orbit⟩
    obtain ⟨K,hK⟩:=hv
    have hh:∃L,h.coast.par.field.PeriodicOrbit L:=⟨_,d.periodic hK⟩
    rwa [h.coincide] at hh
  rintro ⟨G,hG⟩
  have he:h.coast.par.field.PeriodicOrbit G:=by rwa [h.coincide]
  have hv:∃K,h.pole.c.field.PeriodicOrbit K:=⟨_,d.symm.periodic he⟩
  unfold Pole.c at hv;rw [←Tests.spec] at hv
  obtain ⟨K,hK⟩:=hv
  have hy:=c.inverse.conjugacy.periodic hK
  exact ⟨_,hy,wraps h.h h.coast.ht _ hy,h.h.zn.2.1⟩
end Deck.Installed
end Chambers.Skies.Median.Haven