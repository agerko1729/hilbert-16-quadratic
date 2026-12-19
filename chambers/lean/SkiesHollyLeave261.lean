import SkiesHollyEmbark261
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Skies.Median.Haven.Holly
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

variable {m:Plane} {I J L R:ℝ}
open FourCycles FourCycles.One.Stable
open FourCycles.Confinement (disk_return horiz)
open Vale (Core Under)

variable {b:ℝ}

open Sycamore (Twin Plot Banked Pass)
variable {g:ℝ→Params} {t s:ℝ} {n:ℝ→Plane}

variable {a r u:ℝ}

variable {d:ℝ}

open Chambers.Affine Trine Coast
variable {w:Data} {r:Pole w}

def leave (w:Data):=∃t∈Ioo (0:ℝ) 1,(route w t).f∉U∧∀s∈Ioc t 1,(route w s).f∈U
theorem beach (h:w.Roots):Continuous (fun t=>(route w t).f):=
  continuous_iff_continuousAt.mpr (fun t=>((smooth w t).ct (at_roots h _)).fst)
theorem leaves (h:Backing 1 1 w) (he:¬Through w):leave w:=by
  unfold Through at he
  push Not at he
  obtain ⟨s,hs,hf⟩:=he
  have hm:IsClosed {t | (route w t).f∉U}:=open_U.isClosed_compl.preimage (beach h.1.h)
  obtain ⟨t,⟨ht,hj⟩,hh⟩:=((isCompact_Icc (a:=s) (b:=1)).inter_right hm).exists_isGreatest ⟨s,⟨le_rfl,hs.2⟩,hf⟩
  have hv:t<1:=ht.2.lt_of_ne (by intro e;apply hj;rw [e,route_full];exact h.1.reg)
  exact ⟨t,⟨hs.1.trans_le ht.1,hv⟩,hj,fun u hu=>by_contra fun hn=>hu.1.not_ge (hh ⟨⟨ht.1.trans hu.1.le,hu.2⟩,hn⟩)⟩
theorem riding (h:Backing 1 1 w) (ht:t∈Ioc (0:ℝ) 1) (hf:∀s∈Icc t 1,(route w s).f∈U):
    Backing 1 1 (route w t)∧JoinedIn U w.f (route w t).f:=by
  have hr:JoinedIn U (route w 1).f (route w t).f:=by
    have hj:=((convex_Icc (𝕜:=ℝ) t 1).isPathConnected (nonempty_Icc.mpr ht.2)).joinedIn _ (right_mem_Icc.mpr ht.2) _ (left_mem_Icc.mpr ht.2)
    apply (hj.map (beach h.1.h).continuousOn).mono
    rintro _ ⟨u,hu,rfl⟩;exact hf u hu
  rw [route_full] at hr
  have hp:=turns h.1.h (h.1.turns one_pos) (Ioc_subset_Icc_self ht)
  have hv:=h.1.via (at_roots h.1.h _) hp hr
  exact ⟨⟨hv,h.2.1,by rw [value h.1.h,mul_left_comm];exact mul_pos ht.1 h.2.2⟩,hr⟩
theorem interruption (h:Backing 1 1 w) (ha:Level w∨Aligned w) (ht:t∈Ioo (0:ℝ) 1) (hj:(route w t).f∉U):
    (route w t).m<0∧0<(hi (route w t)).δ∧Gust.Bay (route w t):=by
  let z:=route w t
  have hr:z.Roots:=at_roots h.1.h _
  have hp:0<tr z.f z.q:=(value h.1.h t).symm ▸ mul_pos ht.1 (by simpa using h.2.2)
  have hg:¬Tame z:=fun e=>hj (secured (as_branch h) ht (.inr e))
  have hn:z.m≠0:=by
    rcases ha with ha|ha
    · exact fun e=>hj (secured (as_branch h) ht (.inl (ha.on e)))
    exact ha.no_zero (Ioo_subset_Icc_self ht)
  have hm:z.m<0:=(le_of_not_gt fun e=>hg (Tame.source hr hp e)).lt_of_ne hn
  have he:¬Fence.Strict (field z.f) z.q:=fun e=>hg (Tame.of_strict hr e)
  exact ⟨hm,(excludes hr hp h.2.1.le he).1,Gust.serious hr hp h.2.1.le hm he⟩
end Chambers.Skies.Median.Haven.Holly