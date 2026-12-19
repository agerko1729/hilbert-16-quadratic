import SkiesAshAvoid261
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Skies.Median.Haven.Ash
open Ascend Ascend.Basin
open FourCycles (Params)
open FourCycles.One.Stable (Cross)
open FourCycles.Confinement (HasRay)
open Bautin (model)
open Ascend.Shelf (grade)
variable {v:Deck} {p:Params} {f:Coeff} {x y:ℝ}
local notation "δ" => FourCycles.Confinement.delta
open ChamberWeakBound (X)
open Dune (Rest Sun)
open Larch (Bank Proper Sap Grove)

namespace March
variable {a:ℝ}

theorem floating (h:Clear v p):Larch.Floats p:=by
  apply mem_closure_of_tendsto (push_lim h.tree)
  filter_upwards [plump h] with t ht
  exact ⟨h.bright.1,_,ht⟩
theorem apex_clean (h:Clear v p):Hopf.Clean (model (walk p (top p))) (vertex (walk p (top p))):=by
  have ha:top p∈Icc p.A (top p):=⟨(interval h).le,le_rfl⟩
  exact tie_clean (tree h ha) (holds h ha) h.bright.2 (flat h ha) ((ignite ..).trans (finish h.tree))
def clearAt (p:Params) (t:ℝ):=Hopf.Clean (model (walk p t)) (vertex (walk p t))
theorem clean (h:Clear v p) (ha:a∈Icc p.A (top p)):clearAt p a:=by
  refine Duets.forever (Q:=clearAt p) (by rw [clearAt,back h];exact h.clean) ?_ ?_ a ha
  · intro t ht hg
    obtain ⟨y,hy⟩:=shelter (tree h ht) (flat h ht) (high h ht.1) hg
    filter_upwards [(walk_ct h.tree ht.1).eventually hy] with s hs hi
    rcases hi.2.eq_or_lt with rfl|hk
    · exact apex_clean h
    exact (hs (tree h hi)).clean (tree h hi) (holds h hi) (bright h ⟨hi.1,hk⟩) (flat h hi).le
  intro t ht hh
  rcases ht.2.eq_or_lt with rfl|hf
  · exact apex_clean h
  have ha:=Ioc_subset_Icc_self ht
  have he:∀ᶠs in 𝓝[<] t,∃w,Clear w (walk p s):=by
    filter_upwards [Ioo_mem_nhdsLT ht.1] with s hs
    have hk:s∈Ico p.A (top p):=⟨hs.1.le,hs.2.trans hf⟩
    have hu:=Ico_subset_Icc_self hk
    exact ⟨_,holds h hu,tree h hu,bright h hk,flat h hu,high h hs.1.le,hh s (Ioo_subset_Ico_self hs)⟩
  have hk:=tree h ha
  have hu:=holds h ha
  have hd:=bright h ⟨ht.1.le,hf⟩
  have hv:Larch.Floats (walk p t):=isClosed_closure.mem_of_tendsto
    ((walk_ct h.tree ht.1.le).tendsto.mono_left (nhdsWithin_le_nhds (s:=Iio t)))
    (he.mono fun s ⟨w,hw⟩=>floating hw)
  obtain ⟨w⟩:=hv.tight (hk.cool hd.1 hd.2) v
  apply quiet hk hu (fun hg=>avoids h ha he (Larch.offshore hu hk hg))
  intro G hG
  obtain ⟨x,hx⟩:=turn hk.toRest hG
  exact (w.blank (flat h ha).le).2 _ hx
theorem reaches (h:Clear v p) (hf:Nurse f p):Nurse f (walk p (top p)):=by
  have H(t)(ht:t∈Icc p.A (top p)):PathGerm (Side 2) (tag (walk p t)):=
    seed (tree h ht).toRest (flat h ht) (high h ht.1) (clean h ht)
  have ct(t)(ht:t∈Icc p.A (top p)):ContinuousAt (fun t=>tag (walk p t)) t:=
    (tag_ct (z:=code (walk p t)) (tree h ht).toRest.toSun).comp (f:=fun t=>code (walk p t)) (walk_ct h.tree ht.1)
  refine Duets.forever (Q:=fun t=>Nurse f (walk p t)) (by rw [back h];exact hf) ?_ ?_ (top p) ⟨(interval h).le,le_rfl⟩
  · intro t ht hv
    filter_upwards [(ct t ht).eventually (Ash.holds.next hv (H t ht))] with s hs he
    exact hs (H s he).1
  intro t ht hh
  apply isClosed_closure.mem_of_tendsto ((ct t (Ioc_subset_Icc_self ht)).tendsto.mono_left (nhdsWithin_le_nhds (s:=Iio t)))
  filter_upwards [Ioo_mem_nhdsLT ht.1] with s hs using hh s (Ioo_subset_Ico_self hs)
theorem travel (h:Meets f):∃v p,Sap v p∧p.θ<0∧Nurse f p:=by
  obtain ⟨v,p,h,hg⟩:=h
  have ha:top p∈Icc p.A (top p):=⟨(interval h).le,le_rfl⟩
  exact other (tree h ha) (flat h ha) ((ignite ..).trans (finish h.tree)) (high h ha.1) (holds h ha) (apex_clean h) (reaches h hg)
end March
end Chambers.Skies.Median.Haven.Ash