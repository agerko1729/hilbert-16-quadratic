import InletTrace261

/-! Compactness for the nonexpanding return in the split chart. -/
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Sct.Inlet
open Chambers.Affine Wheel
variable {f g k : Coeff} {K H G : Set Plane} {p : Plane} {s t x y : ℝ}
namespace Hit
variable {a:Sheet}
open FourCycles.Confinement (delta_eq)
theorem Down.stays (h:Down (a.F t) x):Limit.AffineLocal.Stays (a.F t) Sheet.Upper (peg x):=by
  obtain ⟨u,hd⟩:=h
  have hz:=(field_eval _ _).trans (a.mark t).1
  have hu:FourCycles.Confinement.HasRay (field (a.F t)) 0 x:=u.1
  rw [delta_eq hu hz,sub_nonpos] at hd
  obtain ⟨G,hG,hr⟩:=hu.orbit hz (sub_eq_zero.mp u.2)
  have he:peg x∈G:=launch0 x ▸ (hG.symm.subset (mem_singleton _)).1
  have hh:Lift.up '' G⊆Sheet.Upper:=by
    rintro _ ⟨p,hp,rfl⟩
    exact (Sheet.upper_up p).mpr (a.above hr.periodic ⟨_,he,by simp [peg]⟩ p hp).le
  obtain ⟨z,T,hz,hK⟩:=Lift.of_periodic hr.periodic
  obtain ⟨r,ht⟩:=hK.symm.subset (mem_image_of_mem Lift.up he)
  refine ⟨_,_,hz.shift r,by simpa using ht,fun s=>hh (hK.subset (mem_range_self (s+r))),?_⟩
  have heq:range (affine ∘ fun s=>z (s+r))=G:=by
    rw [←Wheel.lift_eq hK]
    ext p
    constructor
    · rintro ⟨s,rfl⟩;exact mem_range_self (s+r)
    rintro ⟨s,rfl⟩;exact ⟨s-r,by simp⟩
  rw [←Chambers.Return.multiplier (hz.shift r) (heq.symm ▸ hr)]
  exact hd
def Pointed (p:Base):=vel p.1 0=0 ∧ 0<tr p.1 0 ∧ Root p.1 p.2 ∧ Limit.AffineLocal.Stays p.1 Sheet.Upper (peg p.2)
theorem Down.strong (h:Down (a.F t) x) (ht:0<t):Pointed (a.F t,x):=
  ⟨(a.mark t).1,ht.trans_eq (a.mark _).2.1.symm,h.1,h.stays⟩
variable {ι:Type*} {l:Ultrafilter ι} {F:ι→Coeff} {r:ι→ℝ}
theorem holds (h:a.Plateau) (ht:0≤t) (hw:t^2≤4*a.Δ) (hl:t=0→0<a.Λ)
    (hf:Tendsto F l (𝓝 (a.F t))) (hp:∀ᶠ i in (l:Filter ι),Pointed (F i,r i)):
    ∃ x,Root (a.F t) x ∧ Tendsto r l (𝓝 x):=by
  obtain ⟨m,hm,hG⟩:=Limit.AffineLocal.held Sheet.upper_closed hf (h.upper t) (h.neg_upper t)
    (h.range t).sector.infty.1 (h.expands ht) (hp.mono fun _ hh=>hh.2.2.2)
  have hr:Tendsto r l (𝓝 m.1):=hm.fst_nhds
  have he:peg m.1=m:=Prod.ext rfl (tendsto_nhds_unique tendsto_const_nhds hm.snd_nhds)
  rcases hG with ⟨heq,htr⟩|⟨G,hG,hi⟩
  · have hz:m.1=0:=by rw [←he] at heq;simpa [Sheet.F,vel,hom,peg] using congrArg Prod.snd heq
    have hu:m=0:=by rw [←he,hz];rfl
    rw [hu,(a.mark _).2.1] at htr
    subst t
    rw [hz] at hr
    have hh:=persists (a.mark 0).1 (a.mark 0).2.1 (h.pos.trans_eq (a.mark 0).2.2.symm) (h.plus (hl rfl))
    obtain ⟨i,hi,hn⟩:=(hp.and ((hf.prodMk_nhds hr).eventually hh)).exists
    exact (hn hi.1 hi.2.1 hi.2.2.1).elim
  have hx:0≤m.1:=ge_of_tendsto hr (hp.mono fun _ ht=>ht.2.2.1.radius.le)
  have hx':0<m.1:=by
    rcases hx.eq_or_lt with hx|hx
    swap;exact hx
    obtain ⟨z,hz,hn,⟨T,hT,hper⟩,rfl⟩:=hG
    obtain ⟨u,hu⟩:=hi
    have hv:=(show FourCycles.Loop _ from ⟨z,hz,hn,T,hT,hper⟩).regular u
    exfalso;apply hv
    change (field (a.F t)).eval (z u)=0
    rw [hu,←he,←hx,field_eval];exact (a.mark _).1
  exact ⟨_,(periodic hw hx' hG (he.symm ▸ hi)).1,hr⟩
end Hit
end Chambers.Sct.Inlet
