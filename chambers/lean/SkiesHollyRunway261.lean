import SkiesHollyPaved261
import SkiesBirchSource261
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
variable {w:Data}
def Aim (f:Coeff):=∃w:Data,w.f∈U∧Jet.Linked w∧JoinedIn U f w.f
theorem Aim.prepend {f l:Coeff} (h:Aim f) (he:JoinedIn U l f):Aim l:=by
  obtain ⟨w,hw,hl,hj⟩:=h;exact ⟨w,hw,hl,he.trans hj⟩
theorem Band.install (h:Band v p m) (ht:p.field.trace m=0):∃w,v.Placed p w:=by
  have hp:=h.span
  have hu:Quay p:=⟨hp.pos,hp.q,hp.right,hp.C,(h.toVessel.pole ht).1,hp.back,hp.opens⟩
  apply v.place h.go hu h.high
  intro r he
  exact v.vane_high h.go hp h.prior ⟨r.left,r.right⟩ hp.pos le_rfl
theorem runway (h:v.Placed p w) (hm:Chambers.Hopf.SimpleMark (model p) (vertex p))
    (hg:Chambers.Hopf.first (model p) (vertex p)≠0) (hk:Ash.holds 1 f (model p,vertex p)):
    ∀ᶠt in 𝓝[>] (0:ℝ),Backing 1 1 (atRate w t)∧JoinedIn U f (atRate w t).f:=by
  obtain ⟨k⟩:=Ash.passage h
  have hv:Tendsto (fun s=>((atRate w s).f,w.q)) (𝓝[>] 0) (𝓝 (w.f,w.q)):=
    ((weak_limit h.h h.weak).prodMk_nhds tendsto_const_nhds).mono_left nhdsWithin_le_nhds
  have hu:circle (w.f,w.q)<0:=sub_neg.mpr (weak_turn h.h h.weak)
  have hs:=(k.ct.tendsto _).comp hv
  rw [k.finish] at hs
  filter_upwards [hv.eventually (circle_ct.continuousAt.eventually_lt_const hu),
    hs.eventually (paved hm hg hk),self_mem_nhdsWithin] with t ht hp hT
  let z:=atRate w t
  have ht:Turns z:=sub_neg.mp ht
  have hz:=at_roots h.h t
  have hpos:0<tr z.f z.q:=at_pos h.h hT
  let u:=k.sends (z.f,z.q)
  obtain ⟨hl,hc,hj⟩:=hp (u.zero hz.zn.2.1) (u.trace_eq.trans_lt (mul_neg_of_neg_of_pos u.time hpos))
  have hl:z.f∈U:=(scale_U u.time.ne _).mp (u.push.regular.mp hl)
  have he:(field z.f).cycles=(field z.f).nest z.q:=by
    ext G
    exact ⟨fun hG=>⟨hG,(field_eval ..).trans hz.zn.2.1,wraps hz ht _ hG.1⟩,fun hG=>hG.1⟩
  have hb:(field z.f).cycles.encard=1:=(congrArg Prod.fst u.sizes_same).trans hc
  exact ⟨⟨⟨hz,hl,Prod.ext hb ((congrArg Set.encard he).symm.trans hb)⟩,h.south,mul_pos zero_lt_one hpos⟩,hj.trans (u.path hl).symm⟩
end Chambers.Skies.Median.Haven.Holly