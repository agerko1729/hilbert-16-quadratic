import TridentShape261
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Trident
open FourCycles (Params Loop)
open ChamberFlightRadius (euclid)
open ChamberFlightPeriod (offset)
open Ascend.Basin (Area code form Patch Parcel)
variable {p:Params} {m:Plane} {r:ℝ}
open Chambers.Affine
open Wheel
open FourCycles.Oblique (NegativeFrame)
open Bautin (model)
variable (s:NegativeFrame p) (m:Plane)

variable {s m}
namespace EdgeForm
variable (h:EdgeForm s m)
include h
theorem single {z:Plane} (hv:p.field.eval z=0) (hz:0<z.2) (hx:(tilt s z).1=0):z=m:=by
  have ax {y:Plane} (he:p.field.eval y=0):y=(p.xNull y.2,y.2):=
    Prod.ext (Ascend.Basin.axis_zero h.shape.toArea he).2.1 rfl
  have ca {y:Plane} (he:p.field.eval y=0) (hh:(tilt s y).1=0):Cx s y.2=0:=by
    rw [ax he,Trident.axis] at hh
    exact neg_eq_zero.mp hh
  have hm:=ca h.shape.mark (congrArg Prod.fst h.mt)
  have hy:=ca hv hx
  have eq:z.2=m.2:=by
    rcases lt_trichotomy z.2 m.2 with ht|ht|ht
    · exact ((support s h.shape.toArea h.shape.dn hz ht).1.ne (hy.trans hm.symm)).elim
    · exact ht
    exact ((support s h.shape.toArea h.shape.dn h.shape.up ht).1.ne (hm.trans hy.symm)).elim
  exact (ax hv).trans (eq ▸ (ax h.shape.mark).symm)
theorem onlyEdge {K:Set Plane} (hk:Guard (around s m) K) {z:Plane} (hz:z∈rim K)
    (he:vel (around s m) z=0):markY s m+z.2=0:=by
  have ht: z.1*(markY s m+z.2)=0:=(h.rates z).2.symm.trans (congrArg Prod.snd he)
  refine (mul_eq_zero.mp ht).resolve_left ?_
  intro hn
  let g:=placed2 s m
  obtain ⟨x,ha⟩:=g.conjugacy.map.surjective z
  change here s m x=z at ha
  have hv:vel (model p) x=0:=(frame_zeros g x).mp (show vel (around s m) (here s m x)=0 from ha.symm ▸ he)
  have hw:=aboveRim s m hk h.shape (ha.symm ▸ hz)
  have hh:(tilt s x).1=0:=by
    rw [←ha,delta,h.mt] at hn
    simpa only [Prod.fst_sub,sub_zero] using hn
  have hu:=h.single ((Ascend.evalu p x).trans hv) hw hh
  rw [hu,middle] at ha
  exact hk.nonzero hz.1 ha.symm
theorem safe (hf:m∈p.field.good):Safe (model p) m:=by
  have ht:Node.Focus (jac (model p) m):=by
    rw [Node.Focus,trace_jac,determinant_jac,←field_trace,←field_det,Ascend.model_field]
    exact hf.2
  have hv:vel (model p) m=0:=(Ascend.evalu p m).symm.trans h.shape.mark
  let g:=placed2 s m
  have hr:Rotor (around s m):=rotor_push hv ht g (middle s m) (mul_pos (frame_pos s) (Ascend.ascending _ _ h.shape.up))
  have hd:0<det (around s m) 0:=by
    rw [←middle s m,here,(g.eigenvalues m).2,←field_det,Ascend.model_field];exact h.shape.det
  apply Safe.pull g
  change Safe (around s m) (here s m m)
  rw [middle]
  intro K k j
  have nk:=k.guard hr hd
  obtain ⟨z,hz,he⟩:=nk.knot j
  let w:Edge.Boundary (around s m) K h.shapeAt.m:=⟨nk,h.site,fun z=>(h.rates z).2⟩
  exact w.excludes (w.reaches hz (h.onlyEdge nk hz he).le) (fun z=>(h.rates z).1)
    (fun u hu ht hv=>(add_pos h.site ht).ne' (h.onlyEdge nk hu hv))
end EdgeForm
end Chambers.Trident