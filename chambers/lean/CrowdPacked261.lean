import CrowdCompare261
import OvalRoots261

/-! Every regular degree-two field with four finite zeros and
one direction reaches a reciprocal-root chart up to the two
involutions. Small displacements remove vanishing chart entries. -/
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Fence.Crowd
open Chambers.Affine
open Offset (Raw)
variable {f g : Coeff} {p : Raw}

def row (f : Coeff) := angularTag f=1 ∧ (Zeros.saddles f).ncard=1 ∧
  (Zeros.sources f).ncard+(Zeros.sinks f).ncard=3

theorem row.degree (h : row f) (hf : f∈U) : leadingTag f=2 := by
  have hh := (Zeros.profile_index hf).2
  unfold row at h;omega
theorem row.go (h : row f) (k : Compares f g) : row g := by
  have he := k.kind
  simp only [profile,Zeros.counts,Node.swapSign,Prod.mk.injEq] at he
  unfold row at *;omega
theorem row.full (h : row f) (hf : f∈U) : Full f := by
  intro a b hab
  have hu := ncard_le_ncard (show Chart.marks f⊆{a,b} from fun z hz=>hab _ hz.1)
  have hv := ncard_insert_le a ({b} : Set Plane)
  rw [Chart.mark_count hf,h.2.2] at hu
  rw [ncard_singleton] at hv
  omega

theorem rough (h : p.make∈U) :
    ∃r : Raw,JoinedIn U p.make r.make ∧ r.B≠0 ∧ r.g≠0 := by
  let R := fun s : ℝ=>{p with g:=p.g+s,B:=p.B+s}
  have hc : Continuous (fun s=>(R s).make) := by unfold R Raw.make;fun_prop
  have he : R 0=p := by simp [R]
  have hj : ∀ᶠ s in 𝓝[>] (0:ℝ),JoinedIn U p.make (R s).make := by
    have hh := hc.tendsto 0
    rw [he] at hh
    exact (hh.eventually (Duet.Hyper.near_join h)).filter_mono nhdsWithin_le_nhds
  have hw (x : ℝ) : ∀ᶠ s in 𝓝[>] (0:ℝ), x+s≠0 := by
    by_cases hx : x=0
    · filter_upwards [self_mem_nhdsWithin] with s hs
      simpa [hx] using (show 0<s from hs).ne'
    have hu : Continuous (fun s : ℝ=>x+s) := by fun_prop
    exact (hu.continuousAt.eventually_ne (by simpa using hx)).filter_mono nhdsWithin_le_nhds
  obtain ⟨s,hs,hb,hg⟩ := (hj.and ((hw p.B).and (hw p.g))).exists
  exact ⟨R s,hs,hb,hg⟩

theorem coframed (h : row f) (hf : f∈U) :
    ∃p : Raw,Compares f p.make ∧ p.B≠0 ∧ Oval p ∧ p.g=1 := by
  obtain ⟨p,A,u,hp,hA⟩ := Fence.align hf (h.degree hf)
  have hj := hp.joined hA hf
  obtain ⟨r,hr,hb,hg⟩ := rough hj.target_mem
  have k := compare_join (hj.trans hr)
  have move (p : Raw) (k : Compares f p.make) (hb : p.B≠0) (hg : 0<p.g) :
      ∃r : Raw,Compares f r.make ∧ r.B≠0 ∧ Oval r ∧ r.g=1 := by
    have ho := profile_oval k.regular ((h.go k).degree k.regular) (h.go k).1 hg
    obtain ⟨M,hM,hh,_⟩ := unit_frame ho
    exact ⟨unit p,k.onward (hh.joined hM k.regular),mul_ne_zero hb hg.ne',unit_oval ho,rfl⟩
  rcases lt_or_gt_of_ne hg with hg|hg
  · exact move (reverseY r) (by rw [reversed_make];exact k.flip) (neg_ne_zero.mpr hb) (neg_pos.mpr hg)
  exact move r k hb hg

theorem packed (h : row f) (hf : f∈U) :
    ∃ (w : Binest.Data) (t : ℝ), Compares f (w.F t) ∧ Roots w ∧ Oval (w.chart t) ∧ t≠0 := by
  obtain ⟨p,k,hb,ho,hg⟩ := coframed h hf
  obtain ⟨m,hm,hM⟩ := ho.some_top
  obtain ⟨n,hn,hN⟩ := ho.some_bot
  have he := (h.go k).full k.regular m n
  push Not at he
  obtain ⟨z,hz,hu,hv⟩ := he
  rcases lt_or_gt_of_ne ((rectangular _).point hz ho.offset.ne').1 with hx|hx
  · obtain ⟨u,ha,he⟩ := upper_pack ho (simple_of_mem k.regular) hg hM hm hN hn hz hu hx
    exact ⟨u,p.B,by rwa [Binest.Data.F,he],ha,by rwa [he],hb⟩
  obtain ⟨u,ha,he⟩ := upper_pack ho.opp (simple_of_mem k.swap.regular) hg
    (m:= -n) (n:= -m) (z:= -z) (by rwa [opp_vel]) (neg_pos.mpr hn)
    (by rwa [opp_vel]) (neg_neg_of_pos hm) (by rwa [opp_vel]) (neg_injective.ne hv) (neg_neg_of_pos hx)
  exact ⟨u,(opp p).B,by rw [Binest.Data.F,he];exact k.swap,ha,by rw [he];exact ho.opp,hb⟩
end Chambers.Fence.Crowd
