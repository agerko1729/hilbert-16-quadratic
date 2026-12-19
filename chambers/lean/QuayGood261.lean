import QuayBridge261
open Set Filter Function
open scoped Topology ContDiff
noncomputable section
namespace Chambers.Quay
open FourCycles Confinement One.Stable
open Ascend Ascend.Basin
open Bautin (model)
open Ascend.Basin.Vale (Pin echo)
variable {p:Params} {m:Plane} {x y s t l r L I J:ℝ} {a:Patch→Plane} {u v d:Patch} {f:Coeff}
open Sct.Jump (Site Node F decode D dr dr_eq Hit returns window)
open Sct.Jump.Shoal.Keel (Shelf Visits)
open Sct.Jump (B Knot)
open Sct.Jump.Wire.Flex (Panel)
variable {c:Knot v} {z:ℝ}
open Sct.Jump.Reed (lane begin analytic derivative)
open Sct.Jump (scalar)
open Sct.Jump.Reed (edge alpha value)
open FourCycles.Restoration Ascend.Motion
open ChamberSourceVariation (ray)
open Sct.Jump (g g₀ g_smooth view_eq ratio_eq cols)
open Sct.Jump (Guide Rising tune tune_zero)
open Sct.Jump.Shoal.Keel (line line_move linear speed rising descend)

namespace Merger
def Good (a:Site→Plane) (l r:ℝ) (z:Node):=z.1∈Ioo l r ∧ D a z=0 ∧ 0≤dr a z ∧
    ∀y∈Ioo l r,(y<z.1→D a (y,z.2)≤0) ∧ (z.1<y→0≤D a (y,z.2))

variable (k:Peak v a) (ha:0<(decode v).α) (h:Inner a v x) (hf:Follows a v x)
include k ha h hf
theorem flat:iteratedDeriv 2 (scalar a v) x=0:=by
  rcases Strong.signs k h.1 with h'|h'|h'
  · obtain ⟨t,ht,hh⟩:=(h'.and (Strong.left k ha h)).exists
    exact (ht.asymm hh).elim
  · obtain ⟨t,ht,hh⟩:=(h'.and (hf.right k ha h.1.1)).exists
    exact (ht.asymm hh).elim
  exact h'
theorem sides:∀ᶠ t in 𝓝 x,(t<x→D a (t,v)<0) ∧ (x<t→0<D a (t,v)):=
  (eventually_nhdsWithin_iff.mp (Strong.left k ha h)).and (eventually_nhdsWithin_iff.mp (hf.right k ha h.1.1))
theorem hits {T:Set ℝ} (hT:T∈𝓝 x):∀ᶠ w in 𝓝 v,Peak w a→∃s∈T,Hit a w s:=by
  obtain ⟨l,r,hx,he⟩:=mem_nhds_iff_exists_Ioo_subset.mp
    ((show ∀ᶠ t in 𝓝 x,t∈T from hT).and (sides k ha h hf))
  obtain ⟨q,hq,_,hs⟩:=(show LimitRay a v x from .inr h.1.1).above k
  obtain ⟨s,hs₀,hs'⟩:=exists_between (max_lt hx.1 h.1.1.ray.pos)
  obtain ⟨t,ht,ht₀⟩:=exists_between (lt_min hx.2 hq)
  have hz:s<t:=hs'.trans ht
  have hhS:= (le_max_left ..).trans_lt hs₀
  have hhT:=ht₀.trans_le (min_le_left ..)
  have hr:Sct.Jump.window a v s t:=fun _ hj=>hs _ ⟨((le_max_right ..).trans_lt hs₀).trans_le hj.1,
    hj.2.trans (ht₀.trans_le (min_le_right ..)).le⟩
  have hl: D a (s,v)<0:=(he ⟨hhS,hs'.trans hx.2⟩).2.1 hs'
  have hu: 0<D a (t,v):=(he ⟨hx.1.trans ht,hhT⟩).2.2 ht
  filter_upwards [k.window hr,(k.ca (hr s ⟨le_rfl,hz.le⟩)).eventually_lt_const hl,
    (k.ca (hr t ⟨hz.le,le_rfl⟩)).eventually_const_lt hu] with w hw hl hu hk
  obtain ⟨y,hy,hy',_⟩:=find_cross true (f:=scalar a w) hz (fun _ h=>((hw _ h).regular hk.eval).1.sub analyticAt_id)
    ⟨hl.le,hu.le⟩
  exact ⟨y,(he ⟨hhS.trans_le hy.1,hy.2.trans_lt hhT⟩).1,hk.eval,hk.height,hw y hy,sub_eq_zero.mp hy'⟩

theorem solo (ho:(field f).cycles.encard=1) (hs:Settle f v):
    ∃ᶠ z:Node in 𝓝 (x,v),Label f z.2 ∧ Solo a z.2 z.1:=by
  intro hn
  obtain ⟨S,hS,T,hT,ht⟩:=mem_nhds_prod_iff.mp hn
  obtain ⟨w,hw,hT,hk,hy⟩:=(hs.and_eventually ((show ∀ᶠ w in 𝓝 v,w∈T from hT).and (k.place.and (hits k ha h hf hS)))).exists
  have hg:=hk hw.1.toShore
  obtain ⟨y,hy,hj⟩:=hy hg
  obtain ⟨r,hr⟩:=hg.linked (hg.tr_neg hw.1.active) hw.2 ho
  rw [hr.only _ hj] at hy
  exact ht (show (r,w)∈S×ˢT from ⟨hy,hT⟩) ⟨hw,hr⟩
omit k ha h hf
variable {w:Site}
theorem good (h:Solo a v x) (hx:x∈Ioo l r) (ht:∀y∈Ioo l r,returns a v y):Good a l r (x,v):=by
  refine ⟨hx,h.zero,h.pos.le,fun y hy=>⟨fun hh=>(h.left (ht _ hy).pos hh).le,fun hh=>(h.right hh ?_).le⟩⟩
  exact fun _ hj=>ht _ ⟨hx.1.trans_le hj.1,hj.2.trans_lt hy.2⟩
theorem protects (h:Good a l r (x,v)) (he:D a (x,w)=D a (x,v))
    (hh:∀s∈Ioo l r,AnalyticAt ℝ (D a) (s,v) ∧ AnalyticAt ℝ (D a) (s,w) ∧ dr a (s,v)<dr a (s,w))
    (hy:y∈Ioo l r):¬Critical a w y:=by
  intro hj
  have hc (t:ℝ) (ht:t∈Ioo l r):HasDerivAt (fun s=>D a (s,w)-D a (s,v)) (dr a (t,w)-dr a (t,v)) t:=by
    have hi {u:Site} (hu:AnalyticAt ℝ (D a) (t,u)):HasDerivAt (fun s=>D a (s,u)) (dr a (t,u)) t:=
      by
        have hd:=hu.differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq t ((hasDerivAt_id' t).prodMk (hasDerivAt_const t u)) rfl
        exact hd
    exact (hi (hh t ht).2.1).fun_sub (hi (hh t ht).1)
  have hv:StrictMonoOn (fun s=>D a (s,w)-D a (s,v)) (Ioo l r):=
    strictMonoOn_of_deriv_pos (convex_Ioo _ _) (fun s hs=>(hc s hs).continuousAt.continuousWithinAt)
      (fun s hs=>(hc s (interior_subset hs)).deriv.trans_gt (sub_pos.mpr (hh s (interior_subset hs)).2.2))
  have hp:D a (y,w)=0:=sub_eq_zero.mpr hj.1.fix
  rcases lt_trichotomy x y with hh'|rfl|hh'
  · have hu:=hv h.1 hy hh'
    have ht:= (h.2.2.2 y hy).2 hh'
    dsimp only at hu ht;linarith only [hu,ht,hp,he]
  · exact (h.2.2.1.trans_lt (hh _ hy).2.2).ne' hj.2
  have hu:=hv hy h.1 hh'
  have ht:= (h.2.2.2 y hy).1 hh'
  dsimp only at hu ht;linarith only [hu,ht,hp,he]
end Merger
end Chambers.Quay
