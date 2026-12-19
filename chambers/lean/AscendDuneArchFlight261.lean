import AscendDuneArchPass261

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
namespace Arch
open Bautin.Sky (g off dip railA railB bendK res)
open Bautin.Sky.Pull (Rm Ry RV QV Qy Q_D R_D)
open Bautin.Sky.Press (V factor G K H Hm Hy shape tilt)
open FourCycles.Variation (κ b₀ lam)
open Dune.Stream (lo hi)
variable {p:Params} {s t:ℝ}

open FourCycles (Params)
open Channel (Drag Hitch)
open Bautin.Sky (Mismatch)
variable {v:Shelf.Site}

open FourCycles.One (largeRadius index)
variable {a b:ℝ}

open Dune.Course (Lift Track pace power coeff transport)
variable {g:ℝ→Params} {speed:ℝ→ℝ} {d:ℝ→Base}

open Shelf (room)
local notation "idx"=>FourCycles.One.index
variable {k T : ℝ}

theorem skip (h:Sun p) (hq:1/3<p.q) (hθ:p.θ<0) (hn:room p p.A≠0) (hk:0<k)
    (ht:s≤target p k s) (hr:Near f (line p s)) (hu:∀x∈Icc s (target p k s),Pass p k (target p k s) x):
    Balance.Home false f:=by
  let T:=target p k s
  let g:=slide p k T
  let v:=shove p k T
  let d:=fun x=>boost (g x) (v x)
  have hx (x:ℝ)(hs:x∈Icc s T):idx p <walk p x:=(hierarchy h hq).1.trans (hu _ hs).2.1
  have hp (x:ℝ)(hs:x∈Icc s T):Peak (g x):=⟨hq,(hu x hs).2.1⟩
  have hm (x:ℝ)(hs:x∈Icc s T):Local g (velocity p) d x:=sliding h hn (hu x hs).1 (hx x hs)
  have hv (x:ℝ)(hs:x∈Icc s T):High (g x)∧Boosted (g x) (d x):=
    ⟨high_slide h hθ (hx x hs) hk.le hs.2,_,(hu _ hs).2.2.1.le,rfl⟩
  have h₀:Near f (g s):=by simpa [g,T,starts hk.ne']
  have he:Near f (g T):=by
    apply advance h₀ ht (fun x hx=>⟨(hm _ hx).track.code,by simp [g,slide,sweep,chart]⟩)
      (fun x hx hr=>hr.nurture (.inl ((hp x hx).guarded hr.toSun)))
    intro x hX hb
    have hI:Icc s x⊆Icc s T:=Icc_subset_Icc_right hX.2
    have hg:=hb.proper hX.1 (fun y hy=>hm y (hI hy)) (fun y hy=>hv y (hI hy))
    have hu₀:=Ioc_subset_Icc_self hX
    have hc:High (g x):=(hv _ hu₀).1
    have hr:=hg.rest hc.2.1
    have hk:0≤squeeze (g x):=div_nonneg hc.2.2 (mul_pos hg.pos (add_pos zero_lt_one hg.pos)).le
    have he:0<v x:=(hu _ hu₀).2.2.1
    refine ⟨hg,hθ,hr.pole,fun hn=>?_⟩
    rcases hg.toSun.emits hg.pure hn with hn|hn
    · exact (hu _ hu₀).2.2.2 hg (hp _ hu₀) hr.pole hθ hn
    exact hb.back hX.1 hr hθ (hm _ hu₀).track he.le (add_pos_of_nonneg_of_pos hk he) hn
  apply upper he (hp _ ⟨ht,le_rfl⟩)
  rw [show g T=locus p (walk p T) from stops,locus_score h (hx _ ⟨ht,le_rfl⟩)]

theorem flying (h:Near f p) (hq:1/3<p.q) (hs:0<Ascend.score p) (hn:room p p.A≠0):
    Balance.Home false f:=by
  obtain ⟨t,ht,hg,hp,hr,hF⟩:=step_high h hq hs hn
  obtain ⟨k,hk,hh⟩:=pass h.toSun h.angle hn ht hg hp hr
  obtain ⟨s,hS,hu,hv⟩:=((show ∀ᶠs in 𝓝[<] t,s∈Ioo 0 t from Ioo_mem_nhdsLT ht.1).and
    (hh.filter_mono nhdsWithin_le_nhds)).exists
  obtain ⟨hx,hy⟩:=hF _ (Ioo_subset_Ico_self hS)
  have hT:=increasing h.toSun ((hierarchy h.toSun hq).1.trans hu) ⟨hS.1.le,(hS.2.trans ht.2).le⟩ hy hk
  exact skip h.toSun hq h.angle hn hk hT.le hx hv

theorem positive (h:Near f p) (hs:0<Ascend.score p):Balance.Home false f:=by
  rcases le_or_gt p.q (1/3) with hq|hq
  · exact low h hq
  rcases eq_or_ne (room p p.A) 0 with hn|hn
  swap;exact flying h hq hs hn
  have he:port p=p.A:=sub_eq_zero.mp ((mul_eq_zero.mp ((room_id h.toSun _).symm.trans hn)).resolve_left h.k_pos.ne')
  have hp:Peak p:=⟨hq,(hierarchy h.toSun hq).2.trans_eq he⟩
  have hu:=h.stays (.inl (hp.guarded h.toSun))
  have hz:ContinuousAt (fun a=>chart p a p.β) p.A:=by unfold chart;fun_prop
  rw [←origin h.toWeak.rest] at hu
  have hv:ContinuousAt (fun a=>(p.q*a-p.k)*p.β+p.k*(1+a)^2*p.θ) p.A:=by fun_prop
  have hh:=((hz.eventually hu).and (hv.eventually_mem (Ioi_mem_nhds hs))).filter_mono
    (nhdsWithin_le_nhds (s:=Ioi p.A))
  obtain ⟨a,ha,hz,hv⟩:=(eventually_mem_nhdsWithin.and hh).exists
  have hr:Near f (point p a p.β):=hz rfl
  apply flying hr hq
  · unfold Ascend.score;rw [(zeros h.toSun (h.pos.trans ha)).2];exact hv
  change room p a≠0
  rw [room_id h.toSun a,he]
  exact mul_ne_zero h.k_pos.ne' (sub_ne_zero.mpr ha.ne)
end Arch

end Chambers.Ascend.Dune
