import PorticoVeil261
open Set Filter Function
open scoped Topology ContDiff
noncomputable section
namespace Chambers.Portico
open Chambers.Affine Wheel
variable {f g:Coeff} {p q v w:Plane} {K:Set Plane} {x y t:ℝ}
open FourCycles.Confinement (HasRay)
open Hinge.Pier (Yard)
def Solo (f:Coeff):=(field (-f)).cycles.encard=1
lemma Solo.alone (ho:Solo f) (h:JoinedIn U (-f) g) (k:Yard g 0) (ht:tr g 0<0):Alone g:=
  ⟨h.target_mem,ht,k.1,⟨k.1.zero,yard_dir k⟩,k.2.1,(Sct.Jump.count h).symm.trans ho⟩
lemma Border.alone (h:Border f g) (k:Yard g 0) (ho:Solo f):∃ᶠu in 𝓝 g,Alone u:=by
  have ht:Continuous (fun g:Coeff=>(g,(0:Plane))):=by fun_prop
  exact (h.and_eventually ((ht.tendsto _).eventually k.near)).mono (fun _ hh=>ho.alone hh.1.2.2 (hh.2 hh.1.1) hh.1.2.1)
lemma Border.closed {A:Type*} {l:Filter A} {b:A→Coeff} (h:Tendsto b l (𝓝 g)) (hf:∃ᶠu in l,Border f (b u)):Border f g:=by
  intro hn
  obtain ⟨_,hh,h'⟩:=(hf.and_eventually (h.eventually (eventually_eventually_nhds.mpr hn))).exists
  exact hh h'
lemma Shelter.bordering (h:Shelter f g) (k:Yard g 0) (ht:tr g 0=0) (hc:¬circuit g):Border f g:=by
  have hg:Continuous (fun g:Coeff=>(g,(0:Plane))):=by fun_prop
  have hs:∀ᶠu in 𝓝 g,Ruddy u→Corners.Room u 0 ∧ ¬circuit u:=by
    filter_upwards [(hg.tendsto _).eventually k.near,Limit.simple_no_circuit k.1.simple k.1.inf hc] with u hu hc hz
    exact ⟨(hu hz.1).1,hc⟩
  exact ((shade k.1.zero ht hs).and_eventually h).mono (fun _ h=>⟨h.1.1.1,h.1.1.2,h.2 h.1.1 h.1.2.1⟩)
lemma Shelter.near (h:Shelter f g):∀ᶠk in 𝓝 g,Shelter f k:=eventually_eventually_nhds.mpr h
lemma Alone.right (h:Alone g) (hk:Hit g x) (hy:x<y) (hr:∀s∈Ioc 0 y,HasRay (field g) 0 s):0<gap g y:=by
  by_contra! hn
  obtain ⟨u,hu,he,hb⟩:=FourCycles.One.Stable.find_cross false (f:=gap g) hy
    (fun _ ht=>((hr _ ⟨hk.1.pos.trans_le ht.1,ht.2⟩).regular h.good.1).1.sub analyticAt_id) ⟨hk.2.ge,hn⟩
  exact hb.not_gt (h.slope ⟨hr _ ⟨hk.1.pos.trans_le hu.1,hu.2⟩,he⟩)
def Shelf (g:Coeff) (y:ℝ):=∀s∈Ioc 0 y,HasRay (field g) 0 s
def Noncenter (g:Coeff):=∀r> (0:ℝ),∃x∈Ioo 0 r,gap g x≠0
lemma Shelf.extend (h:Shelf g y) (hy:0<y) (he:vel g 0=0) (hh:Noncenter g):∃r,y<r ∧ Shelf g r ∧ gap g r≠0:=by
  have hz:=(field_eval ..).trans he
  have ha:AnalyticOnNhd ℝ (gap g) (Ioc 0 y):=fun _ ht=>((h _ ht).regular hz).1.sub analyticAt_id
  have hk:∀ᶠt in 𝓝[≠] y,gap g t≠0:=by
    by_contra hn
    obtain ⟨z,hz,hz'⟩:=hh y hy
    exact hz' (ha.eqOn_of_preconnected_of_frequently_eq
      (g:=fun _=>0) (fun _ _=>analyticAt_const) isPreconnected_Ioc ⟨hy,le_rfl⟩ hn ⟨hz.1,hz.2.le⟩)
  have ht:∀ᶠt in 𝓝 y,HasRay (field g) 0 t:=by
    have hl:ContinuousAt (fun t:ℝ=>((g,(0:Plane)),t)) y:=by fun_prop
    exact hl.eventually (Ascend.Basin.Vale.passes hz (h _ ⟨hy,le_rfl⟩)).2
  obtain ⟨a,b,hh',ht⟩:=mem_nhds_iff_exists_Ioo_subset.mp ht
  obtain ⟨r,hr,hv⟩:=((show ∀ᶠt in 𝓝[>] y,t∈Ioo y b from Ioo_mem_nhdsGT hh'.2).and (hk.filter_mono (nhdsGT_le_nhdsNE _))).exists
  exact ⟨r,hr.1,fun s hs=>(le_total s y).elim (fun h' =>h _ ⟨hs.1,h'⟩) (fun h' =>ht ⟨hh'.1.trans_le h',hs.2.trans_lt hr.2⟩),hv⟩
end Chambers.Portico
