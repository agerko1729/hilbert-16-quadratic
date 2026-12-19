import ZephyrStop261

open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Ascend.Dune
open Chambers.Affine
open Offset (Raw)
open Duets (Source Low)
open Bautin.Sky (Pure)
variable {q0 : Raw} {m : Plane} {f : Coeff} {x : Last.Row} {n : ℕ}

open FourCycles (Params)
open Bautin (model)
open Skies.Median (Access)
variable {c : Params} {z : Plane} {b : Bool}
local notation "param" => Shelf.form
local notation "codeP" => Shelf.code
variable {v : Shelf.Site}
open FourCycles Confinement
open FourCycles.One.Stable (Cross)
open Bautin.Sky (Flight Roof)
open Duets (regular_cross)
open FourCycles.Restoration FourCycles.One.Stable
local notation "Δ" => Duets.D
open Fence.Port (Pair)
variable {x y : ℝ}

open Bautin.Sky (Tent res off g)
local notation "δ₀" => Bautin.Sky.dip
namespace Zephyr
variable {p d:Params} {s w:ℝ}

namespace Move
variable {T t:ℝ} (h:Move p m z T)
include h
def site (t:ℝ):Point:=((1+t,base p t),(model (path p t),h.first t))
theorem reg (ht:0≤t):ContinuousAt h.site t:=by
  have ha:=h.pos
  have hc:ContinuousAt (fun x=>model (path p x)) t:=by
    have hw:=Shelf.works (v:=codeP (path p t)) h.left
    simpa only [Function.comp_def,Shelf.recover] using (hw.comp (f:=fun x=>codeP (path p x)) (smooth h.toSun ht))
  unfold site first base
  fun_prop (disch:=positivity)
theorem lowFold (ht:t∈Ioo 0 T) (hs:h.Swept t) (hx:Cross (path p t) (h.first t) x):LowFold (path p t) (h.first t) x:=by
  let k:=sheared h.toSun ht.1.le
  have he:k.widen (h.first t)=m:=k.undo _
  have hb:=k.earlier hx
  rw [he] at hb
  intro y hy hxy
  by_contra! hz
  obtain ⟨_,R,_,_,hr,_,_,hret⟩:=sink_window hx (h.sink (Ioo_subset_Ico_self ht)) hy hxy.le
  have hi:Duets.Span (path p t) (h.first t) y R:=fun _ hx=>hret _ ⟨hy.trans_le hx.1,hx.2⟩
  have hu:=Fence.Port.uniform (w:=(model (path p t),h.first t)) ((evalu _ _).symm.trans hx.zero) hi
  have hc:=h.reg ht.1.le
  have hP:=hu.1 y ⟨le_rfl,(hxy.trans hr).le⟩
  let M(r:ℝ):=(1+t)*x/(1+r)
  have hM:ContinuousAt M t:=by unfold M;fun_prop (disch:=exact k.pos.ne')
  have h₀:M t=x:=by unfold M;field_simp [k.pos.ne']
  have hn:y<M t ∧ M t<R:=by rw [h₀];exact ⟨hxy,hr⟩
  have hh:∀ᶠ r in 𝓝 t,before p m (1+t) (base p t) x (h.site r)∧Duets.Span (path p r) (h.first r) y R∧
      0<Δ (path p r) (h.first r) y ∧ M r∈Ioo y R:=
    (hc.eventually hb).and ((hc.snd.eventually hu.2).and
    ((hc.snd.eventually (hP.eventually_mem (Ioi_mem_nhds hz))).and (hM.eventually_mem (Ioo_mem_nhds hn.1 hn.2))))
  obtain ⟨r,hu,hD,hV,hY,hU⟩:=((show ∀ᶠr in 𝓝[<] t,r∈Ioo 0 t from Ioo_mem_nhdsLT ht.1).and
    (hh.filter_mono nhdsWithin_le_nhds)).exists
  let l:=sheared h.toSun hu.1.le
  have hv:(1+r)/base p r<(1+t)/base p t:=by
    linarith only [amplify h.toSun hu.1.le,amplify h.toSun ht.1.le,climb h.toSun hu.1.le hu.2]
  have hN:Δ (path p r) (h.first r) (M r)<0:=hD _ l (l.undo m) rfl hv (hV _ (Ioo_subset_Icc_self hU))
  obtain ⟨a,b,hg⟩:=(hs r (Ioo_subset_Ico_self hu)).1
  have hj:h.first r=a:=hg.toSun.upper_eq hg.pure hg.up hg.zero (div_pos h.up l.width) (l.mark h.zero)
  rw [hj] at hY hV hN
  have hI:Icc y (M r)⊆Icc y R:=Icc_subset_Icc_right hU.2.le
  obtain ⟨v,hw,hZ,hL⟩:=find_cross false (f:=Δ (path p r) a) hU.1
    (fun u hu=>((hV u (hI hu)).regular hg.zero).1.sub analyticAt_id) ⟨hY.le,hN.le⟩
  have hc:Cross (path p r) a v:=⟨hg.zero,hg.up,hV _ (hI hw),sub_eq_zero.mp hZ⟩
  obtain ⟨a',ha',hF⟩:=hg.rises
  exact (hF _ (hg.toGlass.ones ha' hc).le hc).not_ge hL
end Move

theorem reduction (hp:Rig 1 true p) (ht:0<p.θ):Weak (model p) ∨ Obstacle (model p):=by
  obtain ⟨m,z,k⟩:=hp
  obtain ⟨T,h⟩:=launch_move k ht
  rcases h.exit with hw|⟨t,ht,hs,hf⟩
  · exact Or.inl hw
  unfold Hard at hf
  push Not at hf
  obtain ⟨x,hx,he⟩:=hf
  exact .inr ⟨_,_,x,h.gate ht.1 hs,h.sink (Ioo_subset_Ico_self ht),hx,he,h.lowFold ht hs hx⟩

end Zephyr
end Chambers.Ascend.Dune
