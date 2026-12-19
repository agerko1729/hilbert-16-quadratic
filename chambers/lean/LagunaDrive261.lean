import LagunaPermit261

open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Sct.Hold.Isle
open Wheel Cut
open Inlet.Laguna (Permit)
variable {P:Base} {l:ℝ} {B:Plane}
def Stormless (P:Base):=∀K,Guard P.W K→¬Separate P.W K
def Drive (P F:Base):=∀ᶠ w:Base×Base×ℝ in 𝓝 (P,F,0),0<w.2.2 → Sectorial w.1 →
    Permit (w.1+w.2.2 • w.2.1) → Stormless w.1
theorem Calm.drive (h:Calm P) (he:Pass P B l):Drive P (E B):=by
  obtain ⟨V,hv,hi,hj⟩:=h.out he
  let T:=insert ((1,0):Plane) (storm P)
  have hT:IsCompact T:=(storm_compact h.high).insert _
  have hn:0∉T:=fun h₀=>by
    rcases h₀ with hp|hp
    · simpa using congrArg Prod.fst hp
    exact storm_clear h.wind hp
  have hd:∀x∈T,ContDiffAt ℝ 1 V x:=by
    rintro x (rfl|hx)
    · exact hi
    exact (hj _ hx).1
  obtain ⟨U,S,hu,hU⟩:=Cover.localize hT hn hd
  have hr:∀x∈storm P,checked P (E B) U x:=by
    intro x hx
    have hv:=hU x (mem_insert_of_mem _ hx)
    obtain ⟨h₁,h₂⟩:=hj x hx
    refine ⟨h₁.congr_of_eventuallyEq hv,?_⟩
    rw [stage_reaction,hv.self_of_nhds,hv.fderiv_eq,←stage_reaction];exact h₂
  have ha:=uniform_pair hu h ((hU (1,0) (mem_insert ..)).self_of_nhds.symm ▸ hv) hr
  have ht:Tendsto (fun w:Base×Base×ℝ=>(w.1,w.2,(0:ℝ))) (𝓝 (P,E B,0)) (𝓝 (P,stage (E B))):=
    (continuous_fst.prodMk (continuous_snd.prodMk continuous_const)).tendsto _

  obtain ⟨f,H,g,G,hH,heH,hpH,hG,heG,hpG,hGH⟩:=h.wind
  obtain ⟨x,hx,hx'⟩:=hG.peg
  have hxp:x<1:=by
    by_contra! hn
    have hz:Wheel.peg 1∈closure (Wheel.inner G):=by
      rcases hn.eq_or_lt with hz|hz
      · rw [hz];exact Guard.rim_closure hx'
      exact subset_closure (peg_lt hx' one_pos hz)
    have hn:=hpG.sole hz (show vel P.W (Wheel.peg 1)=0 from (SecWeak.other ..).1)
    simpa [Wheel.peg] using congrArg Prod.fst hn
  have hrot:Rotor P.W:=SecWeak.rotor ..
  have hp:0<spin P.W (Wheel.peg x):=by
    have he:spin P.W (1,0)=0:=by rw [spin,show vel P.W (1,0)=0 from (SecWeak.other ..).1];simp [Affine.wedge]
    simpa [Wheel.peg] using hrot.inner (show ((1,0):Plane)≠0 by simp) he.ge ⟨hx,hxp⟩
  let A:=Base×Base×ℝ
  let a:A:=(P,E B,0)
  let F:=fun w:A=>(w.1+w.2.2 • w.2.1).W
  have hc:Continuous F:=Base.contW.comp (continuous_fst.add (continuous_snd.snd.smul continuous_snd.fst))
  have hlim:Tendsto F (𝓝 a) (𝓝 P.W):=by simpa [F,a] using hc.tendsto a
  have hold:Tendsto (fun w:A=>w.1.W) (𝓝 a) (𝓝 P.W):=(Base.contW.comp continuous_fst).tendsto _
  have hm:Continuous (fun w:A=>liftMap U w.2.2 (Wheel.peg x)):=by unfold liftMap;fun_prop
  have hz:liftMap U a.2.2 (Wheel.peg x)∈Wheel.inner H:=by simpa [a,liftMap] using hGH hx'.1
  have hs:Continuous (fun f:Coeff=>spin f (Wheel.peg x)):=by unfold spin vel hom Affine.wedge;fun_prop
  filter_upwards [ht.eventually ha,hold.eventually ((heH.near hH).and (hpH.near hH hrot)),
    hlim.eventually ((heG.near hG).and ((hpG.near hG hrot).and (hs.continuousAt.eventually_const_lt hp))),
    (hm.tendsto a).eventually ((inner_open hH.finiteSize.isClosed).eventually_mem hz)] with w hw h₁ h₂ h₃ hp hr hpr K hg hk
  obtain ⟨hh,hl⟩:=hw hp hr K hg hk
  have he:fnew w.1 (w.2,0)=(w.1+w.2.2 • w.2.1).W:=by ext i;fin_cases i <;>simp [fnew,fresh,bias]
  change Armored w.1 _ (fnew w.1 (w.2,0)) _ _ at hh
  rw [he] at hh
  have hx:=subset_inner hr hg hk hH h₁.1 (h₁.2 hg.base) h₃
  exact Inlet.Laguna.conflict hh hp hg hr (rush_go hl) hG h₂.1 (h₂.2.1 (SecWeak.origin ..).1) hx
    (fun h=>inner_ne h hx'.1) h₂.2.2 hpr
end Chambers.Sct.Hold.Isle