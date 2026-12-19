import PorticoFilm261
open Set Filter Function
open scoped Topology ContDiff
noncomputable section
namespace Chambers.Portico
open Chambers.Affine Wheel
variable {f g:Coeff} {p q v w:Plane} {K:Set Plane} {x y t:ℝ}
variable {G:Set Plane} {P:Plane→Plane} {R:ℝ}
open FourCycles (launch markRay)
open FourCycles.Confinement (HasRay)
structure Alone (g:Coeff):Prop where
  reg:g∈U
  red:tr g 0<0
  room:Corners.Room g 0
  rot:Rotor g
  good:(0:Plane)∈(field g).good
  one:(field g).cycles.encard=1
def Hit (g:Coeff) (x:ℝ):=x∈Ascend.hits (field g) 0
def gap (g:Coeff):=FourCycles.Confinement.delta (field g) 0
lemma sense (h:Rotor g):0<(jac g 0).1.2:=by simpa [Wheel.initial,wedge,act] using h.rot (1,0) (by simp)
namespace Alone
variable (h:Alone g)
include h
lemma find:∃G,(field g).PeriodicOrbit G:=by
  obtain ⟨G,hG⟩:=encard_ne_zero.mp (h.one.trans_ne one_ne_zero)
  exact ⟨G,hG.1⟩
lemma rule (hg:(field g).PeriodicOrbit G):Guard g G:=periodic_guard h.rot h.room.det hg (h.room.surround hg)
lemma circle (hg:(field g).PeriodicOrbit G):Hinge.Rim g 0 (Wheel.Wash.circle 0 G):=
  Hinge.on_rim hg (h.room.surround hg) h.good (sense h.rot)
lemma peg (hg:(field g).PeriodicOrbit G):∃x,Hit g x ∧ Portico.peg x∈G:=by
  obtain ⟨x,hx,he⟩:=(h.rule hg).point (show (1,0)≠(0:Plane) by simp)
  have hh:Portico.peg x∈G:=by simpa [Portico.peg,Wheel.Wash.peg] using he.1
  exact ⟨x,Hinge.fixed (h.circle hg) hg hx ((Wall.peg_eq x).symm ▸ hh),hh⟩
lemma only (hx:Hit g x) (hy:Hit g y):x=y:=by
  obtain ⟨G,hx,hG⟩:=hx.1.orbit h.good.1 (sub_eq_zero.mp hx.2)
  obtain ⟨H,hy,hH⟩:=hy.1.orbit h.good.1 (sub_eq_zero.mp hy.2)
  have he:=encard_le_one_iff_subsingleton.mp h.one.le (Hinge.cycle h.room h.red.ne hG.periodic).1 (Hinge.cycle h.room h.red.ne hH.periodic).1
  rw [he,hy] at hx;exact FourCycles.launch_injective _ (singleton_injective hx.symm)
lemma slope (hx:Hit g x):0<deriv (gap g) x:=by
  obtain ⟨G,hm,hg⟩:=hx.1.orbit h.good.1 (sub_eq_zero.mp hx.2)
  have hp:=hx.1.pos
  have ht:∀y∈Ioc 0 x,HasRay (field g) 0 y:=(h.circle hg.periodic).all hp ((Hinge.pegs _).mpr (hm.symm.subset (mem_singleton _)).1)
  have hn:deriv (gap g) x≠0:=by
    intro he
    rw [gap,FourCycles.Confinement.delta_eq hx.1 h.good.1,sub_eq_zero] at he
    exact nonneutral h.reg ((Return.neutral_iff_return _).mpr ⟨_,_,_,hg,he⟩)
  have hs:=FourCycles.Confinement.sink_sign (show (field g).attractingFocus 0 from ⟨h.good,(field_trace ..).trans_lt h.red⟩)
  obtain ⟨a,ha,hh⟩:=((hs.filter_mono nhdsWithin_le_nhds).and (Ioo_mem_nhdsGT hp)).exists
  obtain ⟨t,ht',he,hd⟩:=FourCycles.One.Stable.find_cross true (f:=gap g) hh.2
    (fun _ hr=>((ht _ ⟨hh.1.trans_le hr.1,hr.2⟩).regular h.good.1).1.sub analyticAt_id) ⟨(ha (ht _ ⟨hh.1,hh.2.le⟩)).le,hx.2.ge⟩
  have eq:=h.only (show Hit g t from ⟨ht _ ⟨hh.1.trans_le ht'.1,ht'.2⟩,he⟩) hx
  subst t;exact lt_of_le_of_ne hd hn.symm
lemma safe:¬Fall g:=by rintro ⟨x,hx,he,hd⟩;exact hd.not_gt (h.slope ⟨hx,sub_eq_zero.mpr he⟩)
lemma avoid (e:Film f g K P R) (hg:(field g).PeriodicOrbit G) (hp:p∈G):p∉core P R K:=by
  intro hn
  have hu:G⊆core P R K:=by
    obtain ⟨z,hz,_,⟨T,hT,he⟩,rfl⟩:=hg
    obtain ⟨a,rfl⟩:=hp
    rintro _ ⟨b,rfl⟩
    obtain ⟨s,hs,hh⟩:=he.exists_mem_Ico hT b a
    rw [hh];exact e.stays (fun _ _=>hz _) hn hs.1
  obtain ⟨x,hx,hp⟩:=h.peg hg
  have hv:Continuous Portico.peg:=by unfold Portico.peg Wheel.Wash.peg;fun_prop
  have hm:∀ᶠt in 𝓝 x,Portico.peg t∈core P R K:=(hv.tendsto x).eventually (e.inside.mem_nhds (hu hp))
  obtain ⟨a,b,hh,he⟩:=mem_nhds_iff_exists_Ioo_subset.mp hm
  have hj:ret g x=x:=sub_eq_zero.mp hx.2
  have ht:ContinuousAt (ret g) x:=(hx.1.regular h.good.1).1.continuousAt
  have hi:=ht.eventually_lt_const (hj.trans_lt hh.2)
  obtain ⟨r,hr,hq,hp⟩:=((rising_sign (h.slope hx) hx.2).1.and ((hi.filter_mono nhdsWithin_le_nhds).and eventually_mem_nhdsWithin)).exists
  exact h.safe (e.fall h.good (hx.1.pos.trans hp) (sub_pos.mp hr) (fun _ ht=>Film.part (he ⟨(hh.1.trans hp).trans_le ht.1,ht.2.trans_lt hq⟩)))
end Alone
end Chambers.Portico
