import AscendDuneBraidDrop261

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

namespace Braid
open FourCycles Confinement Restoration One.Stable
open Arch.Arc.Loom
open Basin (Area)
variable {p:Params} {s t:ℝ} {v:Shelf.Site}

theorem area (h:Rig 2 true p) (ht:0<p.θ):Area p:=by
  obtain ⟨m,z,k⟩:=h
  obtain ⟨a⟩:=k.toGlass.pair
  obtain ⟨x,hx,hd⟩:=Duets.downward a
  exact region k.toSun ht k.good.away.le hx k.signed hd
theorem top (h:Good p) (k:Area p):Top p:= Equal.top h.toSun h.away h.pure (back h.toSun k)

structure Pin (f:Coeff) (p:Params) (m:Plane) (x:ℝ):Prop extends Good p where
  small:Area p
  safe:¬circuit (model p)
  cold:p.field.trace m<0
  edge:Cross p m x
  flat:deriv (Δ p m) x=0
  touch:Touch 2 true f (codeP p)
theorem reach (h:Backing 2 true c m z) (hc:0<c.θ) (hf:Visit f (model c))
    (ht:0<t) (hs:0<s) (hg:∀u∈Icc 0 t,Stream.Exit (flow c s u)) (he:¬Rig 2 true (flow c s t)):
    ∃u∈Ioc 0 t,∃a x,Pin f (flow c s u) a x:=by
  let g:=fun t=>codeP (flow c s t)
  have hp:Continuous g:=flow_reg c s
  have hh:Stays 2 true f (param (g 0)):=by simp only [g,flow_zero,Shelf.recover];exact ⟨⟨_,_,h⟩,hf⟩
  have hi:Area c:=area ⟨_,_,h⟩ hc
  by_contra! hn
  apply he
  have hst:∀r∈Icc 0 t,Stays 2 true f (param (g r)):=by
    apply Duets.forever (Q:=fun r=>Stays 2 true f (param (g r))) hh
    · exact fun _ _ hh=>(hp.continuousAt.eventually hh.near).mono fun _ hh _=>hh
    intro r hr h₀
    have hu:=attached_left hr.1 hp.continuousAt h₀
    let p:=flow c s r
    have hA:Area p:=by
      have hm:r∈closure (Ico 0 r):=by rw [closure_Ico hr.1.ne];exact ⟨hr.1.le,le_rfl⟩
      obtain ⟨v,hv,hr'⟩:=mem_closure_iff_seq_limit.mp hm
      have hF:Continuous (fun r=>base (flow c s r)):=by dsimp [base,flow];fun_prop
      have hE (n:ℕ):Area (flow c s (v n)):=by
        have hw:Rig 2 true (flow c s (v n)):=by simpa [g] using (h₀ _ (hv n)).1
        exact area hw hc
      exact Basin.Area.survives hi.toIndex ((hF.tendsto _).comp hr') hE
    have hG:Good p:=good (sun h.toSun _ _) hA (hg _ (Ioc_subset_Icc_self hr))
    obtain ⟨m,hm,hy⟩:=hG.toSun.forward
    have hH:p.R p.A<0:=by
      change (flow c s r).R c.A<0
      rw [force_flow,Stream.start h.toSun]
      have hα:=h.toGlass.alpha.2 h.signed
      have hP:=h.pos
      have hR:=hr.1
      exact sub_neg.mpr ((mul_neg_of_neg_of_pos (neg_neg_of_pos hα) (by positivity)).trans (by positivity))
    have h₂:p.field.trace m<0:=hG.heat (b:=true) hy hm hH
    have hS:¬circuit (model p):=by
      intro hn'
      rcases hG.toSun.emits hG.pure hn' with ha|ha
      · exact h.toGlass.cool h.falls₂ (flow_heat hs hr.1) ha
      exact Wing.impossible ha.some hG.toSun.flip.range (back hG.toSun hA)
    have h₃:Hard p m:=by
      intro x hx hN; exact hn r hr m x ⟨hG,hA,hS,h₂,hx,hN,hu⟩
    have hv:=hG.regular hy hm h₂.ne hS h₃ (top hG hA).lower
    apply Stays.limit _ hu
    exact Good.known (by simpa [g,p] using hG) hy (by simpa [g,p] using hm) hu.rig
      (by simpa [g,p] using hv) (by simpa [g,p,side] using h₂)
  simpa [g] using (hst t ⟨ht.le,le_rfl⟩).1
theorem initial (h:Backing 2 true c m z) (hc:0<c.θ) (hf:Visit f (model c)):
    ∃p m x,Pin f p m x:=by
  let t:=|margin c|+1
  have ht:0<t:=by unfold t;positivity
  obtain ⟨s,hs,hg⟩:=choose_flow h.good t
  have he:¬Rig 2 true (flow c s t):=by
    intro hv
    have hA:=area hv hc
    have hm:0≤margin (flow c s t):=by
      unfold margin
      linarith only [hA.top h.down,mul_pos hA.pos hA.theta]
    rw [margin_eq h.toSun] at hm
    unfold t at hm
    linarith only [le_abs_self (margin c),hm]
  obtain ⟨_,_,m,x,h⟩:=reach h hc hf ht hs hg he
  exact ⟨_,_,_,h⟩

end Braid
end Chambers.Ascend.Dune
