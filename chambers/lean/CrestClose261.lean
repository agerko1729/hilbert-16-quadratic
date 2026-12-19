import CrestTrial261
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Crest
open FourCycles (Params Loop)
open Ascend.Basin (Area Patch code form)
open Chambers.Affine
variable {p:Params} {s z:Plane} {L:Loop p.field} {M:ℝ}
open Wheel Strand.March
variable {f:Coeff} {x:Plane} {G:Set Plane} {r:ℝ}
open Ascend.Basin.Turn
open FourCycles (Surrounds launch)
open FourCycles.One.Stable (Cross)
open ChamberFlightRadius (euclid diameterPair)
variable {m:Plane} {J:ℝ}
open scoped ContDiff
variable {k:Coeff}
namespace Bend
variable (d:Bend) {u:ℝ}
variable {y:Plane}

theorem near_edge (h:d.Test p m s k J) (hr:Rotor (central p m)) (hx:x∈track p m s J)
    (hn:x≠0) (hs:d.stripe (start p m s k,(x,u))):
    ∀ᶠ z in 𝓝 (start p m s k,(x,u)),d.stripe z → 0<d.height z → 0<z.1.2.2 →
      vel (next z.1) 0=0 → 0≤spin (past z.1) (d.image z) → d.Raised z ∧ Fired z:=by
  let w:State:=(start p m s k,(x,u))
  obtain ⟨hc,hp⟩:=d.proof_at_edge h hx hs
  have hh:=d.raise (w:=w) hc hp
  have he:next w.1=central p m:=next_start ..
  by_cases hz:left w=0
  · filter_upwards [hh,d.fire (w:=w) hn hz hp] with z h₁ h₂ hv hu ht _ h'
    exact ⟨h₁ hv hu ht,h₂ hv hu ht h'⟩
  have hm:vel (central p m) x≠0:=by unfold left at hz;rw [he] at hz;exact hz
  have hf:0<spin (next w.1) w.2.1:=by rw [he];exact (track_turns hx).angle hr hm
  have hn':Rotor (next w.1):=by rwa [he]
  filter_upwards [hh,live hn' (.inr hf)] with z h₁ h₂ hv hu ht h' _
  exact ⟨h₁ hv hu ht,h₂ h'⟩
theorem near_trial (h:d.Test p m s k J) (hm:m∈p.field.good) (hy:0<m.2) (hj:0<J) (hr:r∈Icc 0 1):
    ∀ᶠ w:Trial in 𝓝 (start p m s k,((x,u),(y,r))),d.pass J w:=by
  let w:Trial:=(start p m s k,((x,u),(y,r)))
  change ∀ᶠ v in 𝓝 w,d.pass J v
  by_cases hh:d.possible J w
  swap
  · filter_upwards [(d.closed_possible J).isOpen_compl.mem_nhds hh] with v hv he
    exact (hv he).elim
  have ht:y∈track p m s J:=hh.1
  have he:x=r • y:=by
    have hv:=hh.2.1
    change d.R 0 x=r • y at hv
    rwa [R0] at hv
  have hS:=Ascend.Basin.rotor hm hy
  have hs:next (state w).1=central p m:=next_start ..
  have hc:ContinuousAt state w:=state_cont.continuousAt
  by_cases h₁:r=1
  · have hg:x∈track p m s J:=by rw [he,h₁,one_smul];exact ht
    have hw:=d.near_edge h hS hg (track_ne hm hj hg) hh.2.2
    filter_upwards [hc.eventually hw] with v hv he hu ht hz hr
    obtain ⟨ha,hb⟩:=hv he.2.2 hu ht hz hr
    exact ⟨fun _=>ha,hb⟩
  have hb:(state w).2.1=0 ∨ 0<spin (next (state w).1) (state w).2.1:=by
    change x=0 ∨ 0<spin (next (state w).1) x
    rw [hs,he]
    rcases hr.1.eq_or_lt with ha|ha
    · exact .inl (by rw [←ha,zero_smul])
    exact .inr (hS.inner (track_ne hm hj ht) (track_turns ht).weak ⟨ha,lt_of_le_of_ne hr.2 h₁⟩)
  have hd:∀ᶠ v:Trial in 𝓝 w,v.2.2.2≠1:=continuousAt_snd.snd.snd.eventually_ne h₁
  have hf:Rotor (next (state w).1):=by rwa [hs]
  filter_upwards [hd,hc.eventually (live hf hb)] with v hv ha _ _ _ hz _
  exact ⟨fun he=>(hv he).elim,ha hz⟩
end Bend
end Chambers.Crest