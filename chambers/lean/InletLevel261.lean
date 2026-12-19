import InletRegion261
import InletShape261
import RibbonCut261

/-! A marked periodic orbit cannot cross the level of
    another equilibrium in a horizontal chart. -/
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Sct.Inlet
open Chambers.Affine Wheel
variable {f g k : Coeff} {K H G : Set Plane} {p : Plane} {s t x y : ℝ}
namespace Sheet
open FourCycles.Perko.Chart (frame height)
variable (a:Sheet)
theorem level_eq (hp:vel (a.F t) p=0) {v:Plane} (he:v.2=p.2) (hv:(vel (a.F t) v).2=0):v=p:=by
  have hh:=a.transverse t p
  rw [hp,Prod.snd_zero] at hh
  rw [a.transverse,he] at hv
  have hn:1+p.2≠0:=by intro h;rw [h,mul_zero,sub_zero] at hh;exact zero_ne_one hh
  exact Prod.ext (mul_right_cancel₀ hn (by linarith only [hh,hv])) he
theorem avoids_level (h:(field (a.F t)).PeriodicOrbit K) (hs:FourCycles.Surrounds K 0)
    (hp:vel (a.F t) p=0) (hn:p≠0):∀v∈K,v.2≠p.2:=by
  obtain ⟨z,hz,hu,⟨T,hT,hper⟩,rfl⟩:=h
  let L:FourCycles.Loop (field (a.F t)):=⟨z,hz,hu,T,hT,hper⟩
  have hb:=a.horiz t
  rintro _ ⟨r,rfl⟩ he
  have hd:HasDerivAt (fun s=>(z s).2) (vel (a.F t) (z r)).2 r:=by rw [←field_eval];exact (hz r).snd
  have hm:(vel (a.F t) (z r)).2≠0:=by
    intro hh
    apply L.regular r
    change (field (a.F t)).eval (z r)=0
    rw [field_eval,a.level_eq hp he hh,hp]
  have hh:∃u,FourCycles.Perko.Chart.frame.y (L.z u)<FourCycles.Perko.Chart.frame.y p:=by
    by_contra! hh
    have hi:IsLocalMin (fun s=>(z s).2) r:=.of_forall fun s=>he.trans_le (by simpa [height,L] using hh s)
    exact hm (hi.hasDerivAt_eq_zero hd)
  have hg:∃u,FourCycles.Perko.Chart.frame.y p<FourCycles.Perko.Chart.frame.y (L.z u):=by
    by_contra! hh
    have hi:IsLocalMax (fun s=>(z s).2) r:=.of_forall fun s=>le_trans (by simpa [height,L] using hh s) he.ge
    exact hm (hi.hasDerivAt_eq_zero hd)
  obtain ⟨⟨u,hu,hu'⟩,⟨v,hv,hv'⟩⟩:=FourCycles.Perko.Chart.frame.foot_straddled hb L hh hg
  have hw:=FourCycles.Perko.Chart.frame.slope_ne hb L u
  rw [hu] at hw
  have hx:=FourCycles.Perko.Chart.frame.normal_from_foot hb (p:=p) rfl hw
  rw [field_eval,hp,height] at hx
  have hfoot:=sub_eq_zero.mp ((mul_eq_zero.mp hx.symm).resolve_left hw)
  have hj:p∈FourCycles.Perko.Chart.frame.chords L:=⟨u,v,hu,hv,hfoot.symm ▸ hu'.le,hfoot.symm ▸ hv'.le⟩
  have hd:=FourCycles.Perko.Chart.frame.chords_angular hb L hs ((field_eval _ _).trans (a.mark t).1) hj hn
  simp [FourCycles.Field.angular,field_eval,hp,FourCycles.wedge] at hd
theorem pole_ne (h:(field (a.F t)).PeriodicOrbit K) (hs:FourCycles.Surrounds K 0)
    (he:x∈a.poles) (hx:x≠0) (hn:x≠1):∀v∈K,1+v.2≠1/x:=by
  have hp:vel (a.F t) (point x)=0:=by rw [a.at_point _ hx,(a.prod_eq _).mpr he,mul_zero,zero_div];rfl
  have hn':point x≠0:=fun h=>hn (by have he:=congrArg Prod.fst h;simp only [point,Prod.fst_zero] at he;linarith only [he])
  intro v hv he
  exact a.avoids_level h hs hp hn' v hv (by unfold point;linarith only [he])
def strip:Set Plane:={p|1/a.v<1+p.2 ∧ 1+p.2<1/a.u}
variable {a}
theorem Inner.strip (h:a.Inner) (hc:(field (a.F t)).PeriodicOrbit K) (hs:FourCycles.Surrounds K 0):K⊆a.strip:=by
  have hu:=a.pole_ne hc hs (x:=a.u) (by simp [poles]) h.1.ne' h.2.1.ne
  have hv:=a.pole_ne hc hs (x:=a.v) (by simp [poles]) (one_pos.trans h.2.2).ne' h.2.2.ne'
  obtain ⟨z,hz,hn,⟨T,hT,hper⟩,rfl⟩:=hc
  let L:FourCycles.Loop (field (a.F t)):=⟨z,hz,hn,T,hT,hper⟩
  obtain ⟨⟨u,hu'⟩,⟨v,hv'⟩⟩:=FourCycles.Perko.Chart.frame.surrounds_level (L:=L) hs
  rw [height,height,Prod.snd_zero] at hu' hv'
  change (z u).2<0 at hu'
  change 0<(z v).2 at hv'
  have h₁:1+(z u).2<1/a.u:=(by linarith only [hu'] :1+(z u).2<1).trans ((one_lt_div h.1).mpr h.2.1)
  have h₂:1/a.v<1+(z v).2:=((div_lt_one (one_pos.trans h.2.2)).mpr h.2.2).trans (by linarith only [hv'])
  have hY:Continuous (fun s=>1+(z s).2):=continuous_const.add L.continuous.snd
  rintro _ ⟨r,rfl⟩
  constructor
  · by_contra! hh
    obtain ⟨s,hs⟩:=intermediate_value_univ r v hY ⟨hh,h₂.le⟩
    exact hv _ (mem_range_self s) hs
  by_contra! hh
  obtain ⟨s,hs⟩:=intermediate_value_univ u r hY ⟨h₁.le,hh⟩
  exact hu _ (mem_range_self s) hs
end Sheet
end Chambers.Sct.Inlet
