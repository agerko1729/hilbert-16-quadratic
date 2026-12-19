import LagoonFlare261
import LagoonBlaze261

open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Sct.Inlet
open Chambers.Affine Wheel
variable {f g k : Coeff} {K H G : Set Plane} {p : Plane} {s t x y : ℝ}
namespace Sheet
variable {a b:Sheet}
theorem Blaze.ember (h:a.Blaze) (hk:a.Ember) (hh:a.u≤x) (hu:x<1):(a.place x).Ember:=by
  rcases hh.eq_or_lt with rfl|hh
  · exact hk
  have hw:(a.place x).Blaze:=⟨h.1.place x,h.2.1.trans hh,hu⟩
  exact ⟨hw.valid,hw.inner.1,hk.2.2.trans (hw.1.down h.2.1.le hh hu)⟩
theorem Blaze.reach (h:a.Blaze) (hk:a.Ember) (hj:a.bears f):a.lower.bears f:=by
  have hc:Continuous a.place:=by unfold place;fun_prop
  obtain ⟨hl,he⟩:=h.1.lower
  rcases le_total a.u a.lowRoof with hi|hi
  · exact hj.step hc (fun _ hu=>h.ember hk hu.1 (hu.2.trans_lt hl.2.2)) hi rfl rfl
  apply hj.travel (isPreconnected_Icc.image _ hc.continuousOn) _ ⟨a.u,⟨hi,le_rfl⟩,rfl⟩ ⟨a.lowRoof,⟨le_rfl,hi⟩,rfl⟩
  rintro _ ⟨u,hu,rfl⟩;exact (hl.ember he hu.1 (hu.2.trans_lt h.2.2)).ashore
theorem Inside.lower_cont (h:a.Inside):ContinuousAt Sheet.lower a:=by
  have hn:0<a.limitU:=sub_pos.mpr h.2.2.2
  have hm:=hn.ne'
  have hv:=(sub_pos.mpr h.2.1).ne'
  have hw:=(sub_pos.mpr h.hw).ne'
  have he:=h.hR.ne'
  have hh:=h.hn.ne'
  have hb:=(sub_pos.mpr h.key.2).ne'
  have hj:=(add_pos (one_div_pos.mpr (sub_pos.mpr h.key.2)) h.heatRoom_pos).ne'
  have hbc:ContinuousAt bar a:=by unfold bar GT GA;fun_prop
  have hdc:ContinuousAt limitU a:=by unfold limitU;fun_prop
  have hrc:ContinuousAt heatRoom a:=by unfold heatRoom P;fun_prop
  unfold Sheet.lower Sheet.place lowRoof;fun_prop
def LowHeat (f:Coeff):=∃a:Sheet,a.Blaze ∧ a.Ember ∧ a.bears f
theorem LowHeat.join (hf:LowHeat f) (hg:LowHeat g):JoinedIn U f g:=by
  have hc:ContinuousOn (lower ∘ loadTub) tub:=by
    intro z hz
    have hn:z.1.1≠0:=hz.1.1.1.ne'
    apply ContinuousAt.continuousWithinAt
    apply (loaded hz).lower_cont.comp
    unfold loadTub;fun_prop
  have hw:IsPreconnected ((lower ∘ loadTub) '' tub):=((isPreconnected_Ioo.prod isPreconnected_Ioo).prod isPreconnected_Ioo).image _ hc
  obtain ⟨a,h,hk,hf⟩:=hf;obtain ⟨b,k,kk,hg⟩:=hg
  have he:=congrArg lower h.1.fits.2
  have ke:=congrArg lower k.1.fits.2
  have ht:b.lower.bears f:=by
    apply (h.reach hk hf).travel hw _ ⟨a.readTub,h.1.fits.1,he⟩ ⟨b.readTub,k.1.fits.1,ke⟩
    rintro _ ⟨u,hu,rfl⟩;exact (loaded hu).lower.2.ashore
  exact ht.join (k.reach kk hg) k.1.lower.2.ashore
theorem bears.hot (hf:a.bears f) (hi:a.Inner) (h:a.Valid) (hs:0≤a.sign):HighHeat f ∨ LowHeat f:=by
  rcases le_or_gt 0 (a.σ 0) with hh|hh
  · have hk:=(show a.Frame from ⟨h.1,hi,hh⟩).flare (hi.2.2.trans h.sorted.2.1) hs
    have hc:Continuous (fun u=> (a.level u).ash):=camp.comp (by unfold level;fun_prop)
    obtain ⟨u,hu,hf⟩:=(eventually_mem_nhdsWithin.and
      (((hc.tendsto a.w).mono_left (nhdsWithin_le_nhds (s:=Ioi a.w))).eventually (Node.Elliptic.Related.near hf))).exists
    have hp:(a.level u).Flare:=⟨hk.1.level _,hk.2⟩
    exact .inl ⟨a.level u,hp,⟨hp.1.2.1.valid h.1 (h.sorted.2.1.trans hu),hi.1,hs.trans_lt (hp.1.climb (hi.2.2.trans h.sorted.2.1) hu)⟩,hf⟩
  have hk:=hi.blaze h hh hs
  have hc:Continuous (fun u=> (a.place u).ash):=camp.comp (by unfold place;fun_prop)
  obtain ⟨u,⟨hu,hu'⟩,hf⟩:=((show ∀ᶠ u in 𝓝[>] a.u,u∈Ioo a.u 1 from Ioo_mem_nhdsGT hi.2.1).and
    (((hc.tendsto a.u).mono_left nhdsWithin_le_nhds).eventually (Node.Elliptic.Related.near hf))).exists
  have hp:(a.place u).Blaze:=⟨hk.1.place _,hk.2.1.trans hu,hu'⟩
  exact .inr ⟨a.place u,hp,⟨hp.valid,hp.inner.1,hs.trans_lt (hp.1.down hk.2.1.le hu hu')⟩,hf⟩
end Sheet
end Chambers.Sct.Inlet
