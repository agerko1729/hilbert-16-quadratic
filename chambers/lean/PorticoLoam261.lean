import PorticoBerry261
open Set Filter Function
open scoped Topology ContDiff
noncomputable section
namespace Chambers.Portico
open Chambers.Affine Wheel
variable {f g:Coeff} {p q v w:Plane} {K:Set Plane} {x y t:ℝ}
namespace Local
open Hinge.Pier (Yard)
open FourCycles.Confinement (HasRay ZeroTrace Signed)
open RootsChart
open FourCycles.Confinement.Hopf (Half)
open FourCycles.Focus.General (D4 D6 D8 mode)
variable {H:Signed (field f) 0} {B:Half H} {r s:ℝ} {u:Data}
variable {v:Leaf}
lemma Berry.bud (h:Berry B r v) (hx:Hit v.1 v.2) (hs:v.2<r) (he:vel v.1 0=0):Bud H v:=by
  have hv:=hx.1.pos
  have hh:= (h.1 _ ⟨hv,hs⟩).2.symm.trans hx.2
  exact ⟨he,hv,(mul_eq_zero.mp hh).resolve_left hv.ne'⟩
lemma Alone.left' (h:Alone g) (hy:Hit g y) (hx:x∈Ioo 0 y)
    (hr:∀s∈Icc x y,HasRay (field g) 0 s):gap g x<0:=by
  by_contra! hn
  obtain ⟨u,hu,he,hb⟩:=FourCycles.One.Stable.find_cross false (f:=gap g) hx.2
    (fun _ ht=>((hr _ ht).regular h.good.1).1.sub analyticAt_id) ⟨hn,hy.2.le⟩
  exact hb.not_gt (h.slope ⟨hr _ hu,he⟩)
def Green (B:Half H) (r:ℝ) (v:Leaf):=∀x∈Ico 0 r,0<seed B (v,x)
lemma Berry.ripe (h:Berry B r v) (hg:Alone v.1) (hx:Hit v.1 v.2) (hs:v.2<r):Green B r v:=by
  have hv:=h.bud hx hs hg.room.zero
  have hh:=h.2.2.2 hv
  intro x he
  have ht:0<x-twin B v:=sub_pos.mpr (hh.1.trans_le he.1)
  rcases lt_trichotomy x v.2 with hi|rfl|hi
  · apply pos_of_mul_neg_right _ (mul_neg_of_neg_of_pos (sub_neg.mpr hi) ht).le
    rw [←hh.2]
    rcases he.1.eq_or_lt with rfl|hp
    · exact h.2.1.mpr hg.red
    have h₁:=Alone.left' hg hx ⟨hp,hi⟩ (fun _ hh=>(h.1 _ ⟨hp.trans_le hh.1,hh.2.trans_lt hs⟩).1)
    rw [(h.1 _ ⟨hp,he.2⟩).2] at h₁
    exact neg_of_mul_neg_right h₁ hp.le
  · have h₁:=hg.slope hx
    rw [h.speed hv hs] at h₁
    exact pos_of_mul_pos_right h₁ (mul_nonneg he.1 ht.le)
  have hp:=hv.2.1.trans hi
  have h₁:=hg.right hx hi (fun _ hh=>(h.1 _ ⟨hh.1,hh.2.trans_lt he.2⟩).1)
  rw [(h.1 _ ⟨hp,he.2⟩).2,hh.2] at h₁
  exact pos_of_mul_pos_right (pos_of_mul_pos_right h₁ hp.le) (mul_pos (sub_pos.mpr hi) ht).le
lemma Berry.healthy (h:Berry B r v) (hv:Bud H v) (hs:v.2<r) (hg:Green B r v):
    Ruddy v.1 ∧ ∀x∈Ioo 0 r,¬Unit v.1 x:=by
  have hh:=h.2.2.2 hv
  have hi:=hv.2.1
  refine ⟨⟨hv.1,h.2.1.mp ?_⟩,fun x hx he=>?_⟩
  · rw [hh.2];exact mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (sub_neg.mpr hi) (sub_pos.mpr hh.1))
      (hg _ ⟨le_rfl,hi.trans hs⟩)
  have hp:=hg x ⟨hx.1.le,hx.2⟩
  have hk:=sub_pos.mpr (hh.1.trans hx.1)
  have ht:gap v.1 x=0:=he.1.2
  rw [(h.1 _ hx).2,hh.2] at ht
  have heq:x=v.2:=sub_eq_zero.mp ((mul_eq_zero.mp ((mul_eq_zero.mp ((mul_eq_zero.mp ht).resolve_left hx.1.ne')).resolve_right hp.ne')).resolve_right hk.ne')
  subst x
  exact ((h.speed hv hs).trans_ne (mul_pos (mul_pos hi hk) hp).ne') he.2
lemma high_entry (h:Data.Tower u) (hv:Data.heat u= -(1/5)) (ho:Solo f) (hb:Border f (Data.model u)):
    ∃ᶠv:Leaf in 𝓝 (Data.model u,0),Alone v.1 ∧ JoinedIn U (-f) v.1 ∧ Hit v.1 v.2:=by
  obtain ⟨H⟩:=(weak u).sectionFlow
  intro hn
  obtain ⟨R,hR,hn⟩:=FourCycles.Confinement.prod_radius hn
  obtain ⟨S,hS,hs⟩:=FourCycles.Confinement.prod_radius ((physical H (weak u)).and (an_front H).eventually_analyticAt)
  obtain ⟨r,hr,hh⟩:=((high_front h hv H).and (Ioo_mem_nhdsGT (lt_min hR hS))).exists
  have hi:ContinuousAt (fun g=>front H (g,r)) (Data.model u):=
    (hs.self_of_nhds r (by rw [abs_of_pos hh.1];exact hh.2.trans_le (min_le_right ..))).2.continuousAt.comp_of_eq
      (continuousAt_id.prodMk continuousAt_const) rfl
  obtain ⟨g,⟨hg,hf⟩,hn,hs,hr⟩:=((enter hb ho (Data.yard h.base)).and_eventually (hn.and (hs.and (hi.eventually_const_lt hr)))).exists
  have hj (x:ℝ) (hx:x∈Ioc 0 r):HasRay (field g) 0 x ∧ gap g x=x*front H (g,x):=
    (hs x (by rw [abs_of_pos hx.1];exact hx.2.trans_lt (hh.2.trans_le (min_le_right ..)))).1 hg.room.zero hx.1
  have ht:=FourCycles.Confinement.sink_sign ⟨hg.good,(field_trace ..).trans_lt hg.red⟩
  obtain ⟨a,ha,hv⟩:=((ht.filter_mono nhdsWithin_le_nhds).and (Ioo_mem_nhdsGT hh.1)).exists
  obtain ⟨t,ht,he,_⟩:=FourCycles.One.Stable.find_cross true (f:=gap g) hv.2
    (fun _ hx=>((hj _ ⟨hv.1.trans_le hx.1,hx.2⟩).1.regular hg.good.1).1.sub analyticAt_id)
    ⟨(ha (hj _ ⟨hv.1,hv.2.le⟩).1).le,((mul_pos hh.1 hr).trans_eq (hj _ ⟨hh.1,le_rfl⟩).2.symm).le⟩
  have hp:=hv.1.trans_le ht.1
  exact hn t (by rw [abs_of_pos hp];exact ht.2.trans_lt (hh.2.trans_le (min_le_left ..))) ⟨hg,hf,(hj _ ⟨hp,ht.2⟩).1,he⟩
end Local
end Chambers.Portico
