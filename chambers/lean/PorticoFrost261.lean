import PorticoFlake261
open Set Filter Function
open scoped Topology ContDiff
noncomputable section
namespace Chambers.Portico
open Chambers.Affine Wheel
variable {f g:Coeff} {p q v w:Plane} {K:Set Plane} {x y t:ℝ}
namespace Hill
open Data (model)
open Hinge.Pier (Yard)
open FourCycles Confinement
variable {S:Set Space} {u:Data} {r:ℝ}
lemma held (h:Lower g x) (hy:Yard g 0)
    (hs:∀p,Hinge.Aligned g p→Chambers.Lift.up p∈S):Limit.AffineLocal.Stays g S (peg x):=by
  have hg:=hy.1.zero
  have he: (field g).eval 0=0:=(field_eval ..).trans hg
  have hd:=h.2.2
  rw [delta_eq h.1 he,sub_nonpos] at hd
  obtain ⟨I,hi,hr⟩:=h.1.orbit he h.2.1
  have ho:peg x∈I:=by
    rw [←Wall.peg_eq];exact (hi.symm.subset (mem_singleton _)).1
  obtain ⟨w,T,hw,hK⟩:=Chambers.Lift.of_periodic hr.periodic
  obtain ⟨t,ht⟩:=hK.symm.subset (mem_image_of_mem Chambers.Lift.up ho)
  refine ⟨fun s=>w (s+t),T,hw.shift t,by simpa using ht,fun s=>?_,?_⟩
  · obtain ⟨q,hq,he'⟩:=hK.subset (mem_range_self (s+t))
    change w (s+t)∈S;rw [←he'];exact hs _ (Hinge.on_orbit hy.1 (yard_dir hy) hr.periodic hq)
  have heq:range (affine ∘ fun s=>w (s+t))=I:=by
    rw [←Wheel.lift_eq hK]
    ext p
    constructor
    · rintro ⟨s,rfl⟩;exact mem_range_self (s+t)
    rintro ⟨s,rfl⟩;exact ⟨s-t,by simp⟩
  rw [←Chambers.Return.multiplier (hw.shift t) (heq.symm ▸ hr)]
  exact hd
lemma narrow (h:Data.Tower u) (hn:¬neutral (model u)) (hr':0<r):
    ∀ᶠk in 𝓝 (model u),Yard k 0→∀x,Portico.Local.Unit k x→x<r:=by
  have hr:=Data.home h.base
  obtain ⟨S,hS,hb,ha⟩:=patch h
  apply Filter.mem_iff_ultrafilter.mpr
  intro l hl
  change ∀ᶠ k in (l:Filter Coeff),Yard k 0→∀x,Portico.Local.Unit k x→x<r
  by_contra! hh
  have h₀:Tendsto id (l:Filter Coeff) (𝓝 (model u)):=tendsto_id.mono_left hl
  have hB:∀ᶠg in (l:Filter Coeff),∃x≥r,Portico.Local.Unit g x ∧ Limit.AffineLocal.Stays g S (peg x):=by
    filter_upwards [hh,h₀.eventually ha] with k hk he
    obtain ⟨hy,x,hx,hj⟩:=hk
    exact ⟨x,hj,hx,held ⟨hx.1.1,sub_eq_zero.mp hx.1.2,hx.2.le⟩ hy he⟩
  obtain ⟨z,hz⟩:=hB.choice
  obtain ⟨x,hx,hu⟩:=Limit.AffineLocal.held hS h₀ (Quay.upper hr.simple hr.inf) (Quay.negative_upper hr.simple hr.inf)
    hr.inf hb (hz.mono fun _ h=>h.2.2)
  have ht:Tendsto z (l:Filter Coeff) (𝓝 x.1):=hx.fst_nhds
  have hp:0<x.1:=hr'.trans_le (ge_of_tendsto ht (hz.mono fun _ h=>h.1))
  have eq:peg x.1=x:=Prod.ext rfl (tendsto_nhds_unique tendsto_const_nhds hx.snd_nhds)
  rcases hu with ⟨hu,hu'⟩|⟨G,hG,hxG⟩
  · rw [h.hearth.unique _ hu hu'] at hp;exact (lt_irrefl (0:ℝ) hp).elim
  have hv:= (Data.yard h.base).2.2
  have hw:=Hinge.fixed (Hinge.on_rim hG (hr.surround hG) Data.good hv) hG hp (by rw [Wall.peg_eq,eq];exact hxG)
  have hj:deriv (gap (model u)) x.1≠0:=fun hd=>hn ((show Portico.Local.Unit (model u) x.1 from ⟨hw,hd⟩).neutral hr.zero)
  obtain ⟨_,hu,hh⟩:=(hz.and ((h₀.prodMk_nhds ht).eventually ((Portico.Local.near_slope hw hr.zero).eventually_ne hj))).exists
  exact hh hu.2.1.2
end Hill
end Chambers.Portico
