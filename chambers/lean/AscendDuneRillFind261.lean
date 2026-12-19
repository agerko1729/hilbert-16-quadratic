import AscendDuneRillPool261
import AscendDuneRillConnect261

open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Ascend.Dune
open Chambers.Affine
open Offset (Raw)
open Duets (Source Low)
open Bautin.Sky (Pure)
variable {p : Raw} {m : Plane} {f : Coeff} {x : Last.Row} {n : ℕ}

open FourCycles (Params)
open Bautin (model)
open Skies.Median (Access)
variable {c:Params} {z:Plane} {b:Bool} {x y : ℝ}
local notation "param" => Shelf.form
local notation "codeP" => Shelf.code
open FourCycles.One.Stable (Cross)
open Bautin.Sky (Flight Roof)
local notation "Δ" => Duets.D

namespace Stream.Rill
open FourCycles Confinement Restoration One.Stable
open Arch.Arc.Loom
variable {p:Params} {s t:ℝ} {v:Shelf.Site}

variable {u:Base} {i:Plane} {B:ℝ}
theorem Pin.guard (h:Pin f p m x) (N:ℝ):∀ᶠk in 𝓝 (0:ℝ),Guard p (k,N):=by
  have hh (y:ℝ) (hy:y∈Icc (-1:ℝ) p.A):0<Rill.floor p (0,N) y:=by
    by_cases he:y=0
    · rw [he];exact floor_zero h.toSun
    rw [floor_value h.toSun he]
    simp only [weight,zero_mul,mul_zero,sub_zero]
    apply mul_pos _ (sq_pos_of_ne_zero he)
    rcases lt_or_gt_of_ne he with he|he
    · have hv:0<p.R (-1):=(div_pos_iff_of_pos_right (add_pos zero_lt_one h.pos)).mp h.good.away
      rcases hy.1.eq_or_lt with rfl|hh
      · exact hv
      exact Dune.rise h.good.pure he hh hv.le
    rcases hy.2.eq_or_lt with rfl|hh
    · exact h.lit
    exact lt_of_not_ge fun hv=>(fall h.good.pure he hh hv).not_ge h.lit.le
  apply isCompact_Icc.eventually_forall_of_forall_eventually
  intro y hy
  have hc:Continuous (fun z:Plane=>Rill.floor p (z.1,N) z.2):=by unfold Rill.floor weight Pi L;fun_prop
  exact (hc.continuousAt.eventually_mem (Ioi_mem_nhds (hh _ hy))).mono (fun z h=>h.le)
def distA (p:Params) (u:Base):=|u.1-stop p|
structure Least (f:Coeff) (c:Params) (i:Plane) (B:ℝ) (u:Base):Prop where
  sun:Sun c
  angle:0<c.θ
  rule:∀u:Base,u.1∈zone c→Rule (body c u) i B
  member:u∈closure (pool f c i B)
  scope:∀w∈pool f c i B,distA c u≤distA c w
  slope:∀w∈pool f c i B,distA c w=distA c u→u.2.1≤w.2.1
theorem Pin.least (h:Pin f p m x):∃i B u,Least f p i B u:=by
  obtain ⟨B,N,δ,hB,hd,hN,hr⟩:=parameters h.toSun h.angle
  obtain ⟨k,hk,hg⟩:=((show ∀ᶠ k in 𝓝[>] (0:ℝ),k∈Ioo 0 δ from Ioo_mem_nhdsGT hd).and
    ((h.guard N).filter_mono nhdsWithin_le_nhds)).exists
  let s:=closure (pool f p (k,N) B)
  have h₀:read p∈s:=by
    apply subset_closure
    refine ⟨start_zone p,hB.le,?_,?_⟩
    · rwa [body_read h.toSun]
    rw [body_read h.toSun];exact ⟨m,x,h⟩
  have hc:Continuous (distA p):=by unfold distA;fun_prop
  have hs:IsCompact s:=pool_compact f p (k,N) B
  obtain ⟨w,hw,hm⟩:=hs.exists_isMinOn ⟨_,h₀⟩ hc.continuousOn
  have hk':IsCompact (s∩{u|distA p u=distA p w}):=hs.inter_right (isClosed_eq hc continuous_const)
  obtain ⟨v,⟨hv,he⟩,hr'⟩:=hk'.exists_isMinOn ⟨w,hw,rfl⟩ (continuous_snd.fst.continuousOn)
  exact ⟨(k,N),B,v,h.toSun,h.angle,hr _ hk,hv,fun _ hu=>he.trans_le (hm (subset_closure hu)),
    fun _ hu he'=>hr' ⟨subset_closure hu,he'.trans he⟩⟩
namespace Least
variable (h:Least f c i B u)
include h
theorem bound:u∈block c B:=block_contains h.member
theorem slim:Slim (body c u):=(tight_slim h.sun h.angle h.member).1
theorem guard:Guard (body c u) i:=(tight_slim h.sun h.angle h.member).2
theorem risk:Rule (body c u) i B:=h.rule _ h.bound.1
theorem good:Good (body c u):=h.guard.good h.risk.pos h.slim
end Least

end Stream.Rill
end Chambers.Ascend.Dune
